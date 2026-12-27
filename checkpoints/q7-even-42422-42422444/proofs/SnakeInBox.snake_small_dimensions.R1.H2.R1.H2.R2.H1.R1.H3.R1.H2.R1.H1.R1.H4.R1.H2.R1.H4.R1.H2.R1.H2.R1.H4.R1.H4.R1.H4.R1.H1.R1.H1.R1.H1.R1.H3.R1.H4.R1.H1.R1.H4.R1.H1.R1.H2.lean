import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s24883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084324429206577840156) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 1144039658134208564) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 1130514568150859812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 1035913683316555804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491159056) (lf 1080969471201902650) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 120410684874907) (lf 828747002958528520) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 14295408787) (lf 954857684640104492) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8265123235300205346880) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 855785094605422618) (lf 195719848296484) (lf 195719848296484)) (lf 3506559)) (node (node (lf 12819095707) (lf 105557411708980) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 882809985267433534) (lf 2007251) (lf 2007251)) (lf 1026920777309929483))) (node (node (node (lf 1204363) (lf 1080949679992504348) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1008906378532044854) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 1130514568553513002) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 253969) (lf 3892740136) (lf 253969) (lf 253969)) (node (lf 3691405347) (lf 1117009263874179130) (lf 3691405347) (lf 3691405347)) (node (lf 8265136760400524181660) (lf 101164197134344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391835)) (node (node (lf 1237129) (lf 864785690750566444) (lf 1237129) (lf 1237129)) (node (lf 1144019871287656606) (lf 1080969471202246720) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16712081639) (lf 101166076182564) (lf 16712081639) (lf 16712081639)) (lf 9060122664)) (node (node (lf 1581201) (lf 1008911876090232884) (lf 1581201) (lf 1581201)) (node (lf 5167996997) (lf 1130488178260787212) (lf 5167996997) (lf 5167996997)) (lf 2023543) (lf 9329000506))) (node (node (node (lf 10000343173) (lf 85769020981276) (lf 10000343173) (lf 10000343173)) (node (lf 95119165653132) (lf 9371810780636921724982) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777753) (lf 138003608961118) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 1695903) (lf 1144014369366392872) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 1144037459110920250) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202833862815) (lf 7453151215494289850380) (lf 140202833862815) (lf 140202833862815)) (lf 3539303)) (node (node (lf 50031738740763) (lf 864785693569187884) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 9371927890719907987540) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 882796791127900198) (lf 69826572574823) (lf 69826572574823)) (lf 94565113888779)) (node (node (lf 12013887651) (lf 1144026463994478644) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1130525562193559572) (lf 5302214727) (lf 5302214727)) (lf 17114783927) (lf 1008922873824018516))) (node (node (node (lf 1237127) (lf 7896161312436369653788) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 9150593966940080570422) (lf 16040468655) (lf 16040468655)) (node (lf 16711885015) (lf 138004682096710) (lf 16711885015) (lf 16711885015)) (lf 3309867)) (node (node (lf 1204243) (lf 1008918473160097832) (lf 1204243) (lf 1204243)) (node (lf 4228341803) (lf 9150503900445091135552) (lf 4228341803) (lf 4228341803)) (node (lf 15101321437) (lf 972854491232124940) (lf 15101321437) (lf 15101321437)) (lf 3252619)) (node (node (lf 86322065875085) (lf 1035922479409578028) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 8855473103149164445786) (lf 125908377182341) (lf 125908377182341)) (node (lf 9372026984762097385646) (lf 882809992917844030) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 125351036878859)) (node (node (lf 125355869642884) (lf 1144031961552699444) (lf 125355869642884) (lf 125355869642884)) (node (lf 794641) (lf 1130496975293464602) (lf 794641) (lf 794641)) (lf 2089087) (lf 1144039658134208523)))) (node (node (node (node (lf 286739) (lf 8412490002516081475612) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1144040757645852724) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522516036) (lf 1130500274633703462) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3350935)) (node (node (lf 95118293082253) (lf 94561490010152) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607917) (lf 963882476215304250) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224362949183415074970) (lf 738665110377365512) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293515)) (node (node (lf 117108525670533) (lf 1035922479140732972) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 9150566950839874437184) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369543845) (lf 972862187813519386) (lf 15369543845) (lf 15369543845)) (lf 112159246352395)) (node (node (lf 14966841503) (lf 119852807700532) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 972885277557702724) (lf 2023635) (lf 2023635)) (lf 105562444922938))) (node (node (node (lf 1597587) (lf 7084369465202851627036) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1080963973643714614) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 138001058758704) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 1187979) (lf 117653515960360) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 1035945568885194810) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825498701911) (lf 1071957875511640072) (lf 69825498701911) (lf 69825498701911)) (lf 3440993)) (node (node (lf 14563860617) (lf 981879282807029804) (lf 14563860617) (lf 14563860617)) (node (lf 4362592305) (lf 9150539935839179931724) (lf 4362592305) (lf 4362592305)) (node (lf 16644882660) (lf 882795691616272420) (lf 16644882660) (lf 16644882660)) (lf 117656804573224)) (node (node (lf 1008911880251736208) (lf 1080969471201902644) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 112713566560397) (lf 1130500272888872972) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447) (lf 136348770959418))) (node (node (node (lf 11074117765) (lf 7527136358968959959068) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 8486421108292781178934) (lf 3288719399) (lf 3288719399)) (node (lf 6510288983) (lf 1130514569895690302) (lf 6510288983) (lf 6510288983)) (lf 3195173)) (node (node (lf 1140957193) (lf 119852807700520) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 1117019159478976570) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612367) (lf 7231799293808627335180) (lf 140202699612367) (lf 140202699612367)) (lf 3457387)) (node (node (lf 120407194837147) (lf 8265060173910305767468) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 9150621005030519259220) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332299202606) (lf 7969786166841337839658) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100059182432267)) (node (node (lf 55528088969251) (lf 1026937269984591924) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731143) (lf 1130496975025029142) (lf 7449731143) (lf 7449731143)) (lf 2039929) (lf 1117010364392734806))) (node (node (node (lf 79174032212100) (lf 9150539909450900865052) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 8855473083357955145782) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 1130534362850115672) (lf 16711950553) (lf 16711950553)) (lf 3244337)) (node (node (lf 3422773267) (lf 1080983764853276712) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 8412670166292385923136) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 972858889278636052) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 1302559) (lf 1144008871808679980) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 9372026973210245202010) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 202317723713584) (lf 1071961177267748926) (lf 202317723713584) (lf 202317723713584)) (lf 126453166161972)) (node (node (lf 88859811084653856798556166) (lf 1080983764853276724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1130511268944838682) (lf 6107603027) (lf 6107603027)) (lf 1720444884563509310) (lf 1117024658043895920)))) (node (node (node (node (lf 1106053) (lf 918820090991247388) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1117024657037197364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530437) (lf 137999849930790) (lf 119311307530437) (lf 119311307530437)) (lf 3383707)) (node (node (lf 112710479093893) (lf 954857684640038952) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564880044) (lf 112157300195386) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832853197) (lf 7453232278088559411208) (lf 14832853197) (lf 14832853197)) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 1144008871808237612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96114251522628260181950494) (lf 8855446067257749012544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012121219142) (lf 7453232293481722200100) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85765396856843)) (node (node (lf 1581215) (lf 7114014772) (lf 1581215) (lf 1581215)) (node (lf 120410416455883) (lf 134699301781512) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 972888576092618822) (lf 2056371) (lf 2056371)) (lf 117653516009483))) (node (node (node (lf 1409359877) (lf 864776894657544220) (lf 1409359877) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 7822284278442500816950) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122610110882003) (lf 1130525564072607792) (lf 122610110882003) (lf 122610110882003)) (lf 3178773)) (node (node (lf 1695889) (lf 126450682724392) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 1008926169741606970) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 8191237149027105013768) (lf 69825364451407) (lf 69825364451407)) (lf 3391845)) (node (node (lf 14564139157) (lf 94565114003500) (lf 14564139157) (lf 14564139157)) (node (lf 12953575601) (lf 9371927886321861476428) (lf 12953575601) (lf 12953575601)) (node (lf 1630363545429098570) (lf 792724798580326438) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060565032)) (node (node (lf 3422904355) (lf 963882476215304244) (lf 3422904355) (lf 3422904355)) (node (lf 120960038027404) (lf 1130514566540247052) (lf 120960038027404) (lf 120960038027404)) (lf 7986798679) (lf 1008911878707740736))) (node (node (node (lf 13221798021) (lf 8412580074508629049372) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 9371864823832450269238) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 134703328313412) (lf 66526963769429) (lf 66526963769429)) (lf 3260711)) (node (node (lf 139273) (lf 131948912001064) (lf 139273) (lf 139273)) (node (lf 9076626847213796245654) (lf 139646433312826) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9371954918371161194702) (lf 7969741114352389636108) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408241)) (node (node (lf 981871590655615114) (lf 8265123224305089069100) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6778691653) (lf 9372062998708729348180) (lf 6778691653) (lf 6778691653)) (node (lf 140203907735759) (lf 999900283755282474) (lf 140203907735759) (lf 140203907735759)) (lf 105557411659787)) (node (node (lf 55528894341157) (lf 1144030862041055284) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 1130507970141470742) (lf 16040845519) (lf 16040845519)) (lf 25233924184) (lf 1144034161448697946))) (node (node (node (lf 352267) (lf 9150548916650155622428) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 918839882200645690) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 630578719320277000) (lf 52232909840411) (lf 52232909840411)) (lf 3424567)) (node (node (lf 12013723795) (lf 1080990361923141672) (lf 12013723795) (lf 12013723795)) (node (lf 483373) (lf 8043744292016778559552) (lf 483373) (lf 483373)) (node (lf 15504023779) (lf 738672806958759958) (lf 15504023779) (lf 15504023779)) (lf 3187075)) (node (node (lf 4228112407) (lf 918834384642424884) (lf 4228112407) (lf 4228112407)) (node (lf 581701) (lf 9372063005305799114848) (lf 581701) (lf 581701)) (node (lf 974931) (lf 999906881764573252) (lf 974931) (lf 974931)) (lf 139646432870411)) (node (node (lf 127005875364007) (lf 1035951066443415604) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 1130525562596212762) (lf 14698586323) (lf 14698586323)) (lf 1148555360443678942) (lf 85765799608348)))) (node (node (node (node (lf 1597573) (lf 1008892084880834588) (lf 1597573) (lf 1597573)) (node (lf 95669055742090) (lf 918834384642457654) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406084) (lf 1130500274902138922) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 1080958476085461032) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 963886874261880890) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 792708305905909768) (lf 15101304989) (lf 15101304989)) (lf 3359063)) (node (node (lf 118209782145171) (lf 8486322023603420708908) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551833775) (lf 9371972915721065496640) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911015) (lf 828759099465662500) (lf 16040911015) (lf 16040911015)) (lf 963856091224653852)) (node (node (lf 1581213) (lf 918839882200645684) (lf 1581213) (lf 1581213)) (node (lf 981897982156300426) (lf 1130522262853320712) (lf 981897982156300426) (lf 981897982156300426)) (lf 9224480056518695862450) (lf 125351036928011))) (node (node (node (lf 2483200005) (lf 981870486714007580) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 8412580088802280210486) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 16845832262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 1302663) (lf 139646432870440) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 1144034160575987770) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162959) (lf 8781623031379431981064) (lf 123710025162959) (lf 123710025162959)) (lf 3359079)) (node (node (lf 972878684649324680) (lf 7822284272944942678060) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 9371981929517390020684) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164155175485482) (lf 101166210400294) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94567328546860)) (node (node (lf 15235063971) (lf 1035940071326974004) (lf 15235063971) (lf 15235063971)) (node (lf 647243) (lf 1130494775867523092) (lf 647243) (lf 647243)) (lf 16712130775) (lf 1117004866834595916))) (node (node (node (lf 188423) (lf 9150449837458353291292) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 8265123229802647207990) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043093) (lf 138002265882694) (lf 136903762043093) (lf 136903762043093)) (lf 3522857)) (node (node (lf 11879456909) (lf 1026926274868150312) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 7896125303430559924288) (lf 136902151184567) (lf 136902151184567)) (node (lf 9371954918370892693662) (lf 882806691430170636) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359091)) (node (node (lf 15944730714125) (lf 8855446056262632734764) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 9371981935014948159574) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144046262788341966) (lf 101166881488944) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 117656804573236)) (node (node (lf 94569074278532) (lf 1035945568885194804) (lf 94569074278532) (lf 94569074278532)) (node (lf 925773) (lf 1130525562327777302) (lf 925773) (lf 925773)) (lf 2056411) (lf 1117015861950873696))) (node (node (node (lf 1400971) (lf 8412724189696705167388) (lf 1400971) (lf 1400971)) (node (lf 62125695639569) (lf 1008911876090232890) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558295504352788506) (lf 7969660047360073564168) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277119)) (node (node (lf 46732801187861) (lf 819749693805723692) (lf 46732801187861) (lf 46732801187861)) (node (lf 532509) (lf 963875880487796800) (lf 532509) (lf 532509)) (node (lf 1035953273856082082) (lf 999900282413105174) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3383707)) (node (node (lf 1302679) (lf 1035927976698888244) (lf 1302679) (lf 1302679)) (node (lf 5973270537) (lf 1130484879457419272) (lf 5973270537) (lf 5973270537)) (node (lf 1666396739890462770) (lf 122058139484230) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963870384875814966)) (node (node (lf 1035927981531652230) (lf 1144037459110920244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134467) (lf 1130500274499485732) (lf 14430134467) (lf 14430134467)) (lf 3187075) (lf 1116978477548240924))))) (node (node (node (node (node (lf 155653) (lf 7527046286976412385308) (lf 155653) (lf 155653)) (node (lf 1333091880732508196) (lf 126450951569460) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1744981) (lf 1130525563267301412) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 81000833945388945089052676) (lf 9371981903129110954012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1116998268757737530) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956933029675210) (lf 693629114103578632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227975)) (node (node (lf 117108525670547) (lf 963864884029063212) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 8412697187890150195264) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789637) (lf 101165405093914) (lf 15369789637) (lf 15369789637)) (lf 3539327)) (node (node (lf 14966579355) (lf 112155286782004) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 1130494775062216712) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 7969876249829001691198) (lf 2007219) (lf 2007219)) (lf 1035927978913873974))) (node (node (node (lf 1335435) (lf 1116978477548339228) (lf 1335435) (lf 1335435)) (node (lf 3288703019) (lf 1026920777309962294) (lf 3288703019) (lf 3288703019)) (node (lf 1761367) (lf 1130522265135022122) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 253963) (lf 105557411659816) (lf 253963) (lf 253963)) (node (lf 3691405331) (lf 1144030862041055290) (lf 3691405331) (lf 3691405331)) (node (lf 1826911) (lf 909828288926007304) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 1515671) (lf 918828887084318764) (lf 1515671) (lf 1515671)) (node (lf 1144019871287591070) (lf 1116998268758081600) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16712081637) (lf 972878685588357156) (lf 16712081637) (lf 16712081637)) (lf 9328558120)) (node (node (lf 1843345) (lf 1026926274868150324) (lf 1843345) (lf 1843345)) (node (lf 5167996941) (lf 1130493675819008012) (lf 5167996941) (lf 5167996941)) (lf 8523817079) (lf 131948912001035))) (node (node (node (lf 11074084997) (lf 1080949679992553500) (lf 11074084997) (lf 11074084997)) (node (lf 96768634421388) (lf 7896125297933001785398) (lf 96768634421388) (lf 96768634421388)) (node (lf 53332287348821) (lf 138004682702958) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 1695919) (lf 105557411708968) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1144039658134208570) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099727) (lf 6051207673089068548108) (lf 122610245099727) (lf 122610245099727)) (lf 3359083)) (node (node (lf 85231410240267290920763402) (lf 8855301941074556616748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 9150593983432754987092) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574799) (lf 7969876236634862157862) (lf 69826572574799) (lf 69826572574799)) (lf 94567328989228)) (node (node (lf 15235113123) (lf 963886874261880884) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1130488178931875862) (lf 6375989323) (lf 6375989323)) (lf 16577781975) (lf 1117009264881107028))) (node (node (node (lf 1368199) (lf 8265096193911231774748) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 9371954895824997842998) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 1130525565817438282) (lf 136904298930389) (lf 136904298930389)) (lf 3391789)) (node (node (lf 1543675923) (lf 1117004865827602472) (lf 1543675923) (lf 1543675923)) (node (lf 4228341787) (lf 9371864829330008408128) (lf 4228341787) (lf 4228341787)) (node (lf 15101321433) (lf 882806691967041556) (lf 15101321433) (lf 15101321433)) (lf 3375481)) (node (node (lf 10537312397) (lf 8855473077860397006892) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276964839618) (lf 9371981937213971415130) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144045712428351662) (lf 104465953243198) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 125353654517812)) (node (node (lf 1368103) (lf 1008926169741606964) (lf 1368103) (lf 1368103)) (node (lf 12396716473472877428752) (lf 1130500273828397082) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 69826438225983) (lf 1080990363466727526)))) (node (node (node (node (lf 548883) (lf 819740897712701468) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 131948912394292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522515988) (lf 138001058676774) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3482023)) (node (node (lf 112710479126669) (lf 819749693805658152) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 981896874993221690) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956382669815962) (lf 7969732104954111623176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178833)) (node (node (lf 954848892909928580) (lf 94565113954348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 9371927879724791709760) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099004218327990436) (lf 8191327230915257237530) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 117656804573195)) (node (node (lf 1302685) (lf 123151745237044) (lf 1302685) (lf 1302685)) (node (lf 99740291179273090748661770) (lf 138001058430984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 999906875724578884) (lf 2023603) (lf 2023603)) (lf 112155286781963))) (node (node (node (lf 1597603) (lf 7527091322972686172188) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 1116992771199549494) (lf 3288703013) (lf 3288703013)) (node (lf 103367511432038939215151174) (lf 1130507971886301232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687)) (node (node (lf 1187975) (lf 119852807651368) (lf 1187975) (lf 1187975)) (node (lf 3557187621) (lf 117654858416186) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701903) (lf 7969849198544423469064) (lf 69825498701903) (lf 69825498701903)) (lf 3490145)) (node (node (lf 1220745) (lf 1008900880973905964) (lf 1220745) (lf 1220745)) (node (lf 175926223028272) (lf 9371900864724097204300) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644964582) (lf 7969876235535350530084) (lf 16644964582) (lf 16644964582)) (lf 119855827861544)) (node (node (lf 1335331) (lf 1116998268757737524) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 138001058463756) (lf 121509793800333) (lf 121509793800333)) (lf 8523800679) (lf 139646432919563))) (node (node (node (lf 13221601413) (lf 7822284264148849655836) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 918834386655871030) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1130522266477199422) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 3288473613) (lf 125351036928040) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1144040757645852730) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612319) (lf 7453160222693544607756) (lf 140202699612319) (lf 140202699612319)) (lf 3285391)) (node (node (lf 120407060603027) (lf 9150503889449974857772) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 9371981933915436531796) (lf 55531042021443) (lf 55531042021443)) (node (lf 140203907735783) (lf 855785095679164458) (lf 140203907735783) (lf 140203907735783)) (lf 100064886702132)) (node (node (lf 29140078370853) (lf 1035944469373550644) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 1130500273559961622) (lf 7449862223) (lf 7449862223)) (lf 206716307161176) (lf 1117010364661170262))) (node (node (node (lf 1138699) (lf 8043744272225569259548) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 9371981917422762115126) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454570708) (lf 1130534363252768862) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309873)) (node (node (lf 5570256915) (lf 1144034160575987752) (lf 5570256915) (lf 5570256915)) (node (lf 11584834533905444192282) (lf 8855392024062220468288) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913040483) (lf 6272631657866327261206) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 2080595991) (lf 9372026947921477763116) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 8855473106447699329120) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194289) (lf 107764488126532) (lf 16175194289) (lf 16175194289)) (lf 131950724382772)) (node (node (lf 88859811120685952419553286) (lf 1117012562409111604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 137999044624410) (lf 5704933395) (lf 5704933395)) (lf 140204310388959) (lf 774704900767809564)))) (node (node (node (node (lf 1138821) (lf 954848888547082268) (lf 1138821) (lf 1138821)) (node (lf 96218878664867) (lf 1144046255204073524) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510330785989) (lf 1130514568285077542) (lf 121510330785989) (lf 121510330785989)) (lf 3178761)) (node (node (lf 112711552835717) (lf 981879282806915112) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 1080976068271767610) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832853149) (lf 7969741112153366380552) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 819749694074175532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117047) (lf 9150593972437638709312) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219110) (lf 7969741127546529169444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235524636)) (node (node (lf 1843359) (lf 131948912001076) (lf 1843359) (lf 1843359)) (node (lf 120410282221763) (lf 137997836664840) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 999917870841004102) (lf 1859795) (lf 1859795)) (lf 117657073008698))) (node (node (node (lf 2483101701) (lf 918820090991296540) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 7896071254737473241142) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 1130534360165761072) (lf 122610110881943) (lf 122610110881943)) (lf 3195157)) (node (node (lf 1302667) (lf 7113965608) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 1035947767908483130) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451359) (lf 972852292208869384) (lf 69825364451359) (lf 69825364451359)) (lf 3424613)) (node (node (lf 1515657) (lf 1080958476085575724) (lf 1515657) (lf 1515657)) (node (lf 12953526449) (lf 8486511192379956658252) (lf 12953526449) (lf 12953526449)) (node (lf 1630363545429098538) (lf 7453277330577507614758) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 131950455947304)) (node (node (lf 11208532131) (lf 981896874993221684) (lf 11208532131) (lf 11208532131)) (node (lf 990904631520952460) (lf 1130522263121756172) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986798647) (lf 1008911878976176192))) (node (node (node (lf 7231862348606289805445) (lf 8486367050803601473564) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 9371900852629469298742) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 138001863196740) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 401425) (lf 139646432919592) (lf 401425) (lf 401425)) (node (lf 9076653869361651826838) (lf 1144046255204073530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265145767599913156766) (lf 765688907164893196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3441009)) (node (node (lf 981870491076804746) (lf 8486484153190006341676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042086981) (lf 8486484176279750525014) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735727) (lf 8191327239711350259754) (lf 140203907735727) (lf 140203907735727)) (lf 105562444922932)) (node (node (lf 88255274378863047984037892) (lf 981902372551442484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130856783569098) (lf 1130511268676403222) (lf 130856783569098) (lf 130856783569098)) (lf 16711884985) (lf 1026943869403299936))) (node (node (node (lf 614411) (lf 9371909845535072895004) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 954868679756480570) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 7969624018563054534664) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522871)) (node (node (lf 12013756563) (lf 131948912394280) (lf 12013756563) (lf 12013756563)) (node (lf 483357) (lf 8265105220901695832128) (lf 483357) (lf 483357)) (node (lf 15369789635) (lf 6494019608349008805910) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 6375596055) (lf 954863182198259764) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 9372063008604333998182) (lf 4765294601) (lf 4765294601)) (node (lf 811091) (lf 1071964475802632260) (lf 811091) (lf 811091)) (lf 100059450884107)) (node (node (lf 819750800901554310) (lf 123152416636980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 1130534358689366042) (lf 14295916739) (lf 14295916739)) (lf 1148555360443678910) (lf 864776894657396764)))) (node (node (node (node (lf 1204359) (lf 1026906483658752028) (lf 1204359) (lf 1204359)) (node (lf 94569476931722) (lf 954863182198292534) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 138001058709546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 1116987273641295912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1008922871206674490) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 7969786148149640167432) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 7896026205551422750854) (lf 819749697295401004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200551833759) (lf 1035933474525855808) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108016365720846502) (lf 792723699068698660) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116978478823964700)) (node (node (lf 1843357) (lf 954868679756480564) (lf 1843357) (lf 1843357)) (node (lf 981896882577490058) (lf 1130525561388253192) (lf 981896882577490058) (lf 981896882577490058)) (lf 2040053) (lf 126450682773515))) (node (node (node (lf 4630683653) (lf 1008892084880883740) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 8486367065097252634678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108004270019068054) (lf 138002266783818) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211543)) (node (node (lf 1433735) (lf 100059450884136) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1035951066443415610) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862871) (lf 828743704692031500) (lf 140202833862871) (lf 140202833862871)) (lf 3408231)) (node (node (lf 1269787) (lf 8265006130714777223212) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 972878685722574886) (lf 1957999) (lf 1957999)) (lf 94561892663307)) (node (node (lf 11476983971) (lf 112157300195380) (lf 11476983971) (lf 11476983971)) (node (lf 647239) (lf 1130496974890811412) (lf 647239) (lf 647239)) (lf 16712130743) (lf 1117004867103031372))) (node (node (node (lf 319495) (lf 9371810766343270563868) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 8486484158687564480566) (lf 11879702699) (lf 11879702699)) (node (lf 14564384981) (lf 134704670638150) (lf 14564384981) (lf 14564384981)) (lf 3195179)) (node (node (lf 1187977) (lf 105560230330408) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 8265060184905422045248) (lf 16711622839) (lf 16711622839)) (node (lf 9371950412022486253726) (lf 101164465569804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3391859)) (node (node (lf 10537361557) (lf 9150593961442522431532) (lf 10537361557) (lf 10537361557)) (node (lf 125908377247941) (lf 9372026971011221946454) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144046262788341934) (lf 1071957878195994672) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 117653515960331)) (node (node (lf 125355869642914) (lf 117654858416180) (lf 125355869642914) (lf 125355869642914)) (node (lf 630801) (lf 1130534358420930582) (lf 630801) (lf 630801)) (lf 2056413) (lf 1117015862219309152))) (node (node (node (lf 1663115) (lf 8855446047466539712540) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 1026926274868150330) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765570287405265141786) (lf 828744803935240200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309887)) (node (node (lf 10182836931262867980292) (lf 94561892728876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 434221) (lf 8855401031261475225664) (lf 434221) (lf 434221)) (node (lf 1876069) (lf 7453367393773962166294) (lf 1876069) (lf 1876069)) (lf 3408255)) (node (node (lf 1564831) (lf 100062672109620) (lf 1564831) (lf 1564831)) (node (lf 729157) (lf 1103464381204840456) (lf 729157) (lf 729157)) (node (lf 2023669) (lf 972888582535184458) (lf 2023669) (lf 2023669)) (lf 1008906381149601846)) (node (node (lf 26940786663461) (lf 1035953265466703924) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134419) (lf 138001058660388) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 774704901304713244))))) (node (node (node (node (node (lf 286725) (lf 7822194192156302082076) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 1080990361923141684) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933972369477) (lf 1130534359360454692) (lf 48933972369477) (lf 48933972369477)) (lf 3285391)) (node (node (lf 81000834017446539126980612) (lf 1144000075715657756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 1144019866924613690) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956933029675162) (lf 7969687068957837836296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293511)) (node (node (lf 14295474325) (lf 981879282806980652) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956091) (lf 981890278997311552) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789605) (lf 972878684917268506) (lf 15369789605) (lf 15369789605)) (lf 9060024331)) (node (node (lf 12819095703) (lf 116553870164020) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1130496974085505032) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 972881979022819390) (lf 2056439) (lf 2056439)) (lf 1080963975187660854))) (node (node (node (lf 1597579) (lf 1144000075715215388) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1035927976698921014) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1130525563669954602) (lf 52232775720983) (lf 52232775720983)) (lf 3162383)) (node (node (lf 647215) (lf 112155286732840) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 981902372551442490) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 972878683709308936) (lf 53332690034775) (lf 53332690034775)) (lf 3473755)) (node (node (lf 1777815) (lf 954857684640153644) (lf 1777815) (lf 1777815)) (node (lf 1144019320927797406) (lf 1144019866924957760) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 136355549855972) (lf 1071957877390688292) (lf 136355549855972) (lf 136355549855972)) (lf 105562176487464)) (node (node (lf 1843393) (lf 1035933474257109044) (lf 1843393) (lf 1843393)) (node (lf 5167947789) (lf 1130494775330652172) (lf 5167947789) (lf 5167947789)) (lf 8121147495) (lf 131950724382778))) (node (node (node (lf 13221568645) (lf 1116978477548388380) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 8043699250522946633782) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 1130511271360757822) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 7600842271574581133446) (lf 112155286781992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 126450951569466) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612375) (lf 6272568601973985820684) (lf 140202699612375) (lf 140202699612375)) (lf 3391851)) (node (node (lf 85232590957989897477251082) (lf 9150449846254446313516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 9371954912317672259668) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 972868784883286054) (lf 69826438324327) (lf 69826438324327)) (lf 1144008871808172043)) (node (node (lf 8338730055520019054755) (lf 981901273039798324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (lf 16577781943) (lf 1117009265149542484))) (node (node (node (lf 9740061023700435124228) (lf 8486457122796149047324) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226795) (lf 9371972910223507357750) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 1130534361910591562) (lf 15101272277) (lf 15101272277)) (lf 3178801)) (node (node (lf 1812111379) (lf 1117009263874179112) (lf 1812111379) (lf 1812111379)) (node (lf 3959775259) (lf 7896161332227578953792) (lf 3959775259) (lf 3959775259)) (node (lf 15101305049) (lf 101165002440724) (lf 15101305049) (lf 15101305049)) (lf 3408249)) (node (node (lf 14832345229) (lf 9371981911925203976236) (lf 14832345229) (lf 14832345229)) (node (lf 954875284410613892) (lf 1080983764853407834) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974385) (lf 972881985465417790) (lf 1974385) (lf 1974385)) (lf 126452897726516)) (node (node (lf 56628540153895) (lf 1035947767908483124) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (lf 1720444884563640414) (lf 1117019160485757030)))) (node (node (node (node (lf 548899) (lf 85765799706652) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 136347495776308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522401300) (lf 1130507971215212582) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3514795)) (node (node (lf 112711552868493) (lf 94561892663336) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 1008918473160097850) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305051) (lf 828753600028393480) (lf 15101305051) (lf 15101305051)) (lf 3342673)) (node (node (lf 1237015) (lf 1080958476085526572) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 8412724209487914467392) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455)) (lf 774704900767711243)) (node (node (lf 12953313437) (lf 125351036928052) (lf 12953313437) (lf 12953313437)) (node (lf 99740291233317385855918090) (lf 1130507969201946632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 8191327254005001420868) (lf 2056419) (lf 2056419)) (lf 112159514787898))) (node (node (node (lf 7158066364012550996100) (lf 7822239228152575868956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1144014369366425654) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 138000521019440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 1302673) (lf 123151745187880) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 1080981565829988410) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701855) (lf 882780298453483528) (lf 69825498701855) (lf 69825498701855)) (lf 3514795)) (node (node (lf 1515669) (lf 1026915279751823404) (lf 1515669) (lf 1515669)) (node (lf 106115691389105) (lf 8043744298613848326220) (lf 106115691389105) (lf 106115691389105)) (node (lf 16644964580) (lf 972867685371658276) (lf 16644964580) (lf 16644964580)) (lf 123154362794024)) (node (node (lf 2617548835) (lf 1144019866924613684) (lf 2617548835) (lf 2617548835)) (node (lf 120960038027460) (lf 1130507969470382092) (lf 120960038027460) (lf 120960038027460)) (lf 8523800663) (lf 139647305891898))) (node (node (node (lf 11074183301) (lf 7896071240443822080028) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 8855355989767643299894) (lf 7449485359) (lf 7449485359)) (node (lf 8120901719) (lf 1130525565012131902) (lf 8120901719) (lf 8120901719)) (lf 3211559)) (node (node (lf 139277) (lf 126450682773544) (lf 139277) (lf 139277)) (node (lf 9076653869361651925158) (lf 131948912394298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699579599) (lf 828752500785184780) (lf 140202699579599) (lf 140202699579599)) (lf 3309935)) (node (node (lf 711654513434574986) (lf 8265096202707324796972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5704884293) (lf 1117009263874359380) (lf 5704884293) (lf 5704884293)) (node (lf 132507192058063) (lf 101166478835754) (lf 132507192058063) (lf 132507192058063)) (lf 3892740107)) (node (node (lf 55528357437477) (lf 1080980466318344244) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 134702523662358) (lf 14966972619) (lf 14966972619)) (lf 25233924214) (lf 1117012563684425818))) (node (node (node (lf 106507) (lf 8265105201110486532124) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1144014369366818870) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 10403094675) (lf 1117015860944044072) (lf 10403094675) (lf 10403094675)) (node (lf 532539) (lf 9150539929242110165056) (lf 532539) (lf 532539)) (node (lf 7181475939) (lf 6493992586751244533782) (lf 7181475939) (lf 7181475939)) (lf 3506553)) (node (node (lf 4228112411) (lf 100059450884148) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 9150621011627589025888) (lf 6912925767) (lf 6912925767)) (node (lf 16175186096) (lf 909834889216999492) (lf 16175186096) (lf 16175186096)) (lf 136347495333899)) (node (node (lf 88859811120685952352403462) (lf 1144034160575987764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 1130514567479771162) (lf 6107619411) (lf 6107619411)) (lf 140204310257855) (lf 85765396955164)))) (node (node (node (node (lf 1204357) (lf 963856087936040988) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 1144050653250650164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237829) (lf 1130525563401519142) (lf 121510599237829) (lf 121510599237829)) (lf 3211529)) (node (node (lf 112711552966797) (lf 1035922479140667432) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880016) (lf 1117004865827602490) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101305045) (lf 828759097586614280) (lf 15101305045) (lf 15101305045)) (lf 3473749)) (node (node (lf 12282159251) (lf 7084369473998944649260) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117039) (lf 9371954901322555981888) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400238163494748198) (lf 765702101304426532) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 85765799510027)) (node (node (lf 15101075615) (lf 136347495383092) (lf 15101075615) (lf 15101075615)) (node (lf 8043708269824413548682) (lf 1130514566271811592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763) (lf 119852807700491))) (node (node (node (lf 1409392645) (lf 954848888547131420) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8043645207327418089526) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568621101266) (lf 138001461477438) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3227925)) (node (node (lf 1433739) (lf 131948911951912) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 119853881704506) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195735) (lf 999873890375745544) (lf 123710025195735) (lf 123710025195735)) (lf 3457381)) (node (node (lf 1777801) (lf 1144008871808286764) (lf 1777801) (lf 1777801)) (node (lf 106115624272048) (lf 9150593979034708475980) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545428901930) (lf 7969786164642314584102) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 136348770959400)) (node (node (lf 11476967587) (lf 1008918473160097844) (lf 11476967587) (lf 11476967587)) (node (lf 120960037978252) (lf 1130525561656688652) (lf 120960037978252) (lf 120960037978252)) (lf 17114800375) (lf 1116998270033264704))) (node (node (node (lf 1105927) (lf 864776897476165660) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 8043744286519220420662) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 1130522266879852612) (lf 8120967257) (lf 8120967257)) (lf 3424553)) (node (node (lf 9731940489) (lf 918839882200645672) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1144050653250650170) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161194654) (lf 7969759128750899150860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3457393)) (node (node (lf 981871590588432522) (lf 981879283881033772) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 9150593984532266614870) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203773452495) (lf 855785096081817648) (lf 140203773452495) (lf 140203773452495)) (lf 112155286732807)) (node (node (lf 125905692565667) (lf 1008923970718318644) (lf 125905692565667) (lf 125905692565667)) (node (lf 794703) (lf 137998776188950) (lf 794703) (lf 794703)) (lf 1121531563521802424) (lf 1035951068658057312))) (node (node (node (lf 1155211) (lf 8265123215508996046876) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 963875879145439290) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 828743704423596040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 14161240211) (lf 139646433312808) (lf 14161240211) (lf 14161240211)) (node (lf 532533) (lf 8412679173491640680512) (lf 532533) (lf 532533)) (node (lf 15369789603) (lf 828759098526138390) (lf 15369789603) (lf 15369789603)) (lf 3416479)) (node (node (lf 6375858207) (lf 1008906378532012084) (lf 6375858207) (lf 6375858207)) (node (lf 729159) (lf 1130480481410842632) (lf 729159) (lf 729159)) (node (lf 811059) (lf 111063023042630) (lf 811059) (lf 811059)) (lf 864791188308672523)) (node (node (lf 1035923583015338118) (lf 1080987063388209204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (lf 1148555360443547838) (lf 954848888546983964)))) (node (node (node (node (lf 1335431) (lf 1035913683047710748) (lf 1335431) (lf 1335431)) (node (lf 95668988559498) (lf 963870381587251254) (lf 95668988559498) (lf 95668988559498)) (node (lf 9002984002601856041108) (lf 1130507971483648042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765)) (node (node (lf 7527046286980976582794) (lf 1144008871808172072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 116555346772026) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 855785093397463048) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 1237141) (lf 8855256905078282829868) (lf 1237141) (lf 1237141)) (node (lf 864796144030826654) (lf 8855473088855513284672) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175128805) (lf 7969786163542802956324) (lf 16175128805) (lf 16175128805)) (lf 94560953106439)) (node (node (lf 12953297041) (lf 963875879145439284) (lf 12953297041) (lf 12953297041)) (node (lf 981897982089117834) (lf 1130534357481406472) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007269) (lf 7114014727))) (node (node (node (lf 4630814725) (lf 1026906483658801180) (lf 4630814725) (lf 4630814725)) (node (lf 96768634470564) (lf 864791191127326774) (lf 96768634470564) (lf 96768634470564)) (node (lf 1108007568621101206) (lf 134704671424600) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3227927)) (node (node (lf 1695879) (lf 918834384642424872) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 123152416636986) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025162911) (lf 7231790286609372577804) (lf 123710025162911) (lf 123710025162911)) (lf 3424615)) (node (node (lf 50029725442067) (lf 8412580083304722071596) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 8412679184486756958292) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 999900283486847014) (lf 62129856929895) (lf 62129856929895)) (lf 94567328596012)) (node (node (lf 12013854883) (lf 1080976068271767604) (lf 12013854883) (lf 12013854883)) (node (lf 778319) (lf 134702523645972) (lf 778319) (lf 778319)) (lf 17114783975) (lf 963886877550231636))) (node (node (node (lf 581639) (lf 8265060165114212745244) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 9371927874227233570870) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930391) (lf 138003205521478) (lf 136904298930391) (lf 136904298930391)) (lf 3244331)) (node (node (lf 11879456905) (lf 1144019866924613672) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 8486421113790339317824) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 909828289194442764) (lf 1843297) (lf 1843297)) (lf 3424627)) (node (node (lf 10537361549) (lf 8855464070661142249516) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289221) (lf 9150593986731289870426) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 882802288686039088) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 119852807651339)) (node (node (lf 1026915284114751620) (lf 1080981565829988404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7584096333) (lf 1130493676758532122) (lf 7584096333) (lf 7584096333)) (lf 2007261) (lf 1144037459715145824))) (node (node (node (lf 1155085) (lf 9371954881531346681884) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1035933474257109050) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610379350227) (lf 675614715594063880) (lf 122610379350227) (lf 122610379350227)) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 864785690750517292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 434205) (lf 9150548936441364922432) (lf 434205) (lf 434205)) (node (lf 195719848542276) (lf 972859988790263830) (lf 195719848542276) (lf 195719848542276)) (lf 3441023)) (node (node (lf 1826975) (lf 1080963973643681844) (lf 1826975) (lf 1826975)) (node (lf 565257) (lf 1130485978969063432) (lf 565257) (lf 565257)) (node (lf 2056437) (lf 999917876880851032) (lf 2056437) (lf 2056437)) (lf 1008906381418037302)) (node (node (lf 22542605918217) (lf 125351439925300) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (lf 3219847) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 548869) (lf 8264916049926136627228) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1117019159478976564) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 81000834017453136398098442) (lf 9372026939125384740892) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 954875276826345530) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029609626) (lf 828752500516749320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195211)) (node (node (lf 14295408773) (lf 1008900880973856812) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 8855419045659984740416) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 999900282681540634) (lf 125909316706469) (lf 125909316706469)) (lf 100064618266635)) (node (node (lf 14966579351) (lf 117653516009524) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 1130500272620437512) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 8191327250706466537534) (lf 2023651) (lf 2023651)) (lf 105557411708939))) (node (node (node (lf 1335443) (lf 819740897981153308) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 100062672142390) (lf 3020251173) (lf 3020251173)) (node (lf 48934106488855) (lf 1130534359763107882) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 116553870114856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1008923970718318650) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 999900281473581064) (lf 69825498701915) (lf 69825498701915)) (lf 3318163)) (node (node (lf 12416376969) (lf 963864884029112364) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 9372026958916594040896) (lf 1581121) (lf 1581121)) (node (lf 16108011748) (lf 855774093852000292) (lf 16108011748) (lf 16108011748)) (lf 112159246352424)) (node (node (lf 15101075601) (lf 105560230330420) (lf 15101075601) (lf 15101075601)) (node (lf 121509793849541) (lf 1130496974353940492) (lf 121509793849541) (lf 121509793849541)) (lf 8121147479) (lf 136347495383051))) (node (node (node (lf 10000375941) (lf 1144000075715264540) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 8265060179407863906358) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 138001460543550) (lf 66526426882133) (lf 66526426882133)) (lf 3293467)) (node (node (lf 1187857) (lf 117653516009512) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1080990361923141690) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099679) (lf 6493929530858903093260) (lf 122610245099679) (lf 122610245099679)) (lf 3441003)) (node (node (lf 85232590957989897410068490) (lf 9371810775139363586092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1017928978064244931) (lf 9371972926716181774420) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826438291535) (lf 8191327237512327004198) (lf 69826438291535) (lf 69826438291535)) (lf 100064618266676)) (node (node (lf 1351717) (lf 1008922871206674484) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1130494776001740822) (lf 6375989319) (lf 6375989319)) (lf 16577650871) (lf 1008923973335646294))) (node (node (node (lf 9731907717) (lf 954848890023739420) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 1035927976967716918) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 1130525566756962392) (lf 16711885013) (lf 16711885013)) (lf 3211569)) (node (node (lf 1812127763) (lf 981902372551442472) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 8265096213702441074752) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709958095064) (lf 7453367392674450538516) (lf 123709958095064) (lf 123709958095064)) (lf 3424633)) (node (node (lf 990878240020267148) (lf 1080958476085968940) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878448541828) (lf 1144034160576118874) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584210993) (lf 999903583229689918) (lf 7584210993) (lf 7584210993)) (lf 126450682724363)) (node (node (lf 88858040197222780681601030) (lf 119853881704500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 1130507970409906202) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382) (lf 136348770959466)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657495068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 139646433312820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510599237843) (lf 1130511269750145062) (lf 121510599237843) (lf 121510599237843)) (lf 3547567)) (node (node (lf 95118293049477) (lf 864785690750451752) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 1035940071326974010) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853205) (lf 747672309632122888) (lf 14832853205) (lf 14832853205)) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 1116987273641361452) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 8486511185782886891584) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 747687702794911780) (lf 61029808136231) (lf 61029808136231)) (lf 85765396856839)) (node (node (lf 15100797085) (lf 126450682773556) (lf 15100797085) (lf 15100797085)) (node (lf 113813212455107) (lf 1130511267736879112) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 8781623064364780814404) (lf 2056403) (lf 2056403)) (lf 116553870163979))) (node (node (node (lf 872488965) (lf 9371765730346996776988) (lf 872488965) (lf 872488965)) (node (lf 3288702989) (lf 7527136373262611120182) (lf 3288702989) (lf 3288702989)) (node (lf 103367511405016791359471638) (lf 1130514568956166192) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223)) (node (node (lf 1433745) (lf 125351036878888) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 1144031961552699450) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 7969876220142187741192) (lf 69825364451415) (lf 69825364451415)) (lf 3375461)) (node (node (lf 1777813) (lf 1035922479140782124) (lf 1777813) (lf 1777813)) (node (lf 12953575609) (lf 9150548943038434689100) (lf 12953575609) (lf 12953575609)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459)) (lf 126450682626059)) (node (node (lf 2886000675) (lf 954875276826345524) (lf 2886000675) (lf 2886000675)) (node (lf 112713499443340) (lf 137998105100300) (lf 112713499443340) (lf 112713499443340)) (lf 8523800631) (lf 954868683447631936))) (node (node (node (lf 13221666949) (lf 8265006121918684200988) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 1130534361105285182) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 3288473609) (lf 7114014760) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 136347495776314) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699579551) (lf 7969732107153134878732) (lf 140202699579551) (lf 140202699579551)) (lf 3375473)) (node (node (lf 8043492070650799079562) (lf 9150539918246993887276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778626117) (lf 1144030862041235540) (lf 6778626117) (lf 6778626117)) (node (lf 132507192058031) (lf 972878685991010346) (lf 132507192058031) (lf 132507192058031)) (lf 9328607284)) (node (node (lf 55528894308389) (lf 1117009263874179124) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 138001058545686) (lf 16040714443) (lf 16040714443)) (lf 206716307161176) (lf 1144034161180262490))) (node (node (node (lf 221195) (lf 8412679153700431380508) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 9372026953419035902006) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 828739306377019400) (lf 52232909905995) (lf 52232909905995)) (lf 3359031)) (node (node (lf 10403111059) (lf 1144039658134208552) (lf 10403111059) (lf 10403111059)) (node (lf 483381) (lf 9371900858127027437632) (lf 483381) (lf 483381)) (node (lf 7181492323) (lf 828752501456273430) (lf 7181492323) (lf 7181492323)) (lf 3539321)) (node (node (lf 6375596059) (lf 864791188308672564) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1117015860944126048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 972885284000301124) (lf 974947) (lf 974947)) (lf 136348770959412)) (node (node (lf 127005875298467) (lf 1026943867054456884) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430150867) (lf 1130522264061280282) (lf 14430150867) (lf 14430150867)) (lf 140203773386943) (lf 819740897712603164)))) (node (node (node (node (lf 1335429) (lf 981870486713958428) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 864791188308705334) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 94565113888808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564863632) (lf 1144026463994478650) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101305037) (lf 7231916385199915925512) (lf 15101305037) (lf 15101305037)) (lf 3490133)) (node (node (lf 14429905047) (lf 8412535047308448284716) (lf 14429905047) (lf 14429905047)) (node (lf 140200686117023) (lf 8855464081656258527296) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007335) (lf 7969759141945038684196) (lf 15504007335) (lf 15504007335)) (lf 85771235573788)) (node (node (lf 1286289) (lf 139646432919604) (lf 1286289) (lf 1286289)) (node (lf 927853687049044106) (lf 1103500665089097736) (lf 927853687049044106) (lf 927853687049044106)) (lf 1728691) (lf 119856096297018))) (node (node (node (lf 2483134469) (lf 963856087936090140) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 8265006136212335362102) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917878962176150) (lf 16443179078) (lf 999917878962176150) (lf 999917878962176150)) (lf 3277077)) (node (node (lf 1695883) (lf 136347495333928) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 1080983764853276730) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202833862875) (lf 8191327221019652587528) (lf 140202833862875) (lf 140202833862875)) (lf 3506533)) (node (node (lf 1777849) (lf 7527136367765052981292) (lf 1777849) (lf 1777849)) (node (lf 1597507) (lf 8855473095452583051340) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 882806693175001126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94561490010123)) (node (node (lf 12013838499) (lf 1026932871938015284) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 1008918475777507404))) (node (node (node (lf 73735) (lf 8855301932278463594524) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 9371909859828724056118) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 1130534361507938372) (lf 123709622509781) (lf 123709622509781)) (lf 3457321)) (node (node (lf 1187981) (lf 954868679756480552) (lf 1187981) (lf 1187981)) (node (lf 12953526455) (lf 7822338327135587500096) (lf 12953526455) (lf 12953526455)) (node (lf 9371954918371161129118) (lf 7969786150348663422988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3482023)) (node (node (lf 1286173) (lf 8855419034664868462636) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 8486529212276024311894) (lf 125907840311491) (lf 125907840311491)) (node (lf 140203773452463) (lf 882806693846089776) (lf 140203773452463) (lf 140203773452463)) (lf 116553870114827)) (node (node (lf 125905692565637) (lf 1026938369496236084) (lf 125905692565637) (lf 125905692565637)) (node (lf 794701) (lf 1130514567211335702) (lf 794701) (lf 794701)) (lf 2089211) (lf 1080987064931844192))) (node (node (node (lf 1269899) (lf 9371927859933582409756) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 981890277923356730) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224209946) (lf 666607516339306504) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244351)) (node (node (lf 1220629) (lf 1144046255204073512) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 8486466149786613104704) (lf 532525) (lf 532525)) (node (lf 15504007331) (lf 101165136658454) (lf 15504007331) (lf 15504007331)) (lf 3359103)) (node (node (lf 1302683) (lf 1026920777309929524) (lf 1302683) (lf 1302683)) (node (lf 581641) (lf 1103463281693196296) (lf 581641) (lf 581641)) (node (lf 679987) (lf 118759604551750) (lf 679987) (lf 679987)) (lf 954863185889493046)) (node (node (lf 1035927981061849222) (lf 1117015860944044084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 1130496975964553252) (lf 14698602707) (lf 14698602707)) (lf 1148555359906676926) (lf 1026906483658653724)))) (node (node (node (node (lf 1597575) (lf 85769020932124) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 981884780365168694) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 138000118366250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 100059182432296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 1080980466318344250) (lf 3959873587) (lf 3959873587)) (node (lf 14832738461) (lf 882806691161735176) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 12416376981) (lf 9371765739143089799212) (lf 12416376981) (lf 12416376981)) (node (lf 1144019871287656622) (lf 9150620994035402981440) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16711999717) (lf 855785095276511268) (lf 16711999717) (lf 16711999717)) (lf 94567328481320)) (node (node (lf 15101075613) (lf 981890277923356724) (lf 15101075613) (lf 15101075613)) (node (lf 1679437) (lf 1130485979237498892) (lf 1679437) (lf 1679437)) (lf 2007253) (lf 7114014731))) (node (node (node (lf 9463472261) (lf 1035913683047759900) (lf 9463472261) (lf 9463472261)) (node (lf 96768634470540) (lf 8855301946572114755638) (lf 96768634470540) (lf 96768634470540)) (node (lf 1108007568553951382) (lf 138003206307928) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277079)) (node (node (lf 1433759) (lf 1026920777309929512) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 1117015860944044090) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202833862863) (lf 666609715362562060) (lf 140202833862863) (lf 140202833862863)) (lf 3457383)) (node (node (lf 50031738724379) (lf 8486367059599694495788) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 9150548947436481200212) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574827) (lf 1071957877524906022) (lf 69826572574827) (lf 69826572574827)) (lf 1026915279751708683)) (node (node (lf 15235080355) (lf 1117004865827602484) (lf 15235080355) (lf 15235080355)) (node (lf 909391) (lf 137998641971220) (lf 909391) (lf 909391)) (lf 17114783959) (lf 963886874261880843))) (node (node (node (lf 1122439) (lf 8855355975473992138780) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 8855446061760190873654) (lf 12819243183) (lf 12819243183)) (node (lf 15101272279) (lf 138003608223814) (lf 15101272279) (lf 15101272279)) (lf 3260715)) (node (node (lf 1450129) (lf 981896874993221672) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 8855355995265201438784) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556818520) (lf 972878683977744396) (lf 193520556818520) (lf 193520556818520)) (lf 3506547)) (node (node (lf 14832345243) (lf 9371972904725949218860) (lf 14832345243) (lf 14832345243)) (node (lf 125907840311429) (lf 1035947768177016922) (lf 125907840311429) (lf 125907840311429)) (node (lf 1144046262788145326) (lf 972874282441424944) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 123154362794036)) (node (node (lf 125355399856260) (lf 1117010363385823284) (lf 125355399856260) (lf 125355399856260)) (node (lf 925793) (lf 1130494776270176282) (lf 925793) (lf 925793)) (lf 16779215068) (lf 1035953267681312868))) (node (node (node (lf 42334217805837) (lf 9371972895929856196636) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191824) (lf 105560230330426) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610379350219) (lf 7969669054559328321544) (lf 122610379350219) (lf 122610379350219)) (lf 3547567)) (node (node (lf 10537312403) (lf 918828887084269612) (lf 10537312403) (lf 10537312403)) (node (lf 368669) (lf 9371909865326282195008) (lf 368669) (lf 368669)) (node (lf 195719848542244) (lf 8191327228716233981974) (lf 195719848542244) (lf 195719848542244)) (lf 3473791)) (node (node (lf 10671579287) (lf 1144014369366392884) (lf 10671579287) (lf 10671579287)) (node (lf 729097) (lf 1130488177992351752) (lf 729097) (lf 729097)) (node (lf 2007267) (lf 1071975470918910040) (lf 2007267) (lf 2007267)) (lf 1026920779659116598)) (node (node (lf 26940786663433) (lf 1080989262411497524) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 137999715713060) (lf 14698569875) (lf 14698569875)) (lf 3227907) (lf 774704901707366428))))))
set_option maxRecDepth 524288 in
private def p24883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99410c821d043e06ac7294e9d835e143c0f64e999cb238a2065c0cf01962dd2747c1fb03fe2e0272dc22d044a2fda30bc6e10c2d2c7602d81ff1d1d01ae161866b00d63a6463485d9178e2c740b4816b17be38f403b8e0b1ca2030c13280291c9a2e942b68c07073a08942b38c130a5e259a035c06b00de01c45ef8c070302396a58ec66b178e2c7402c8c69077e09342eb80a70c52180431e832f063e0ac408749578c02255a74dc059014e39ac0894e99819e3a5e0998b82963b03840738b1c9d2b034c0534e93867a0ed258ece3917bd2c6e2eb8b1b163a1504592466782662e122fec1e10302382c0768bbb1c82055c02d824d0bae0cbc728831f174e0ac401a80810c3a187c2fc85fd0c96199c0f5827d0a7a15044b44e9184422e8a747c03100c93a362eb85910b0a05ec71e82d106493a2e609850f18b13a26379861e9c47388c13e4e87856238a271ac5791c6a1aba742c049012d396672c864e9d071894378861c9d0301d401f80969cff175c565853f158939f62ed803f0082059a73dc53f12c518be1e283c918b1182605386090c5d39e631480a69ceb061471385d706460c9419382b1050219942fc86250c96029c0f58e749cef016c02e8c109ceb05045ef4e7383560872736c1af03d1399e19d842906dd396e70582651caf009c10e4e5584ca0872713c0771c4d2eae2eb896312ce15144b5495980e208940658e668cd7395472681e11cae19ac60d49578c7a043a335ce5b18d2395472b8e4d04d2175c0bd8323064a0b1c3358baa80070194001810e84ff09fc053466b979e018c739816b0cd51d0e1df8e6c8cd701640658225064e094c038874312ae03141db866a92af17642eb80b1034e15b426b8567188225ac4ab84a712b11d0e03d87430a5e30ea739cbe51ce306647204e5b9852395e1348e3c9cab09a40318e570366396c0bd8e549cdf39ac05346058c0a029a590c6e10c792c762eb8b271642151458e4e6b8c7a396637086288c0b18143154e5584d2035c72b80751caa018c63485d706460c940628327058e394472c821f1cc639ac6148bcf00b20edc736c24d01a619ae053856704ff18b413f86078c0e19aa735cbcf02d62f92734ce6917e205cc5e14e6982d605bc5ec4e67849a389402c805d17a9398e037807117c139660d9804903b1395e13480751caa018c63485d702f60c8c192832705820b1c06b80c51ca2395c72c8c1b179e30a45f2825302d6398a732c5451211398e03783b700b239860698e249cbf2f840b58bc89cb330a472c8bfa9c3f01d40b18e1e9cb3088460d46398de218e272bc5d704d20c941608e59007e395a72ec56704f9396e16081f29cb309a403a8e55047a175c19180d70332025a72bcbfb185208045c548cd8bae08244698545119922562eb8897113a151444a4e5583760872302c6050c7e043a729c24900b6175c0538e250c520c9c300831f0c9e0ac40f34e5182ba3902727ce431c9b08fc121807904ca3922725c2431c9306d410e4e47875231841b88c569c8b1bcc3134e4382f6175c12f8331064538ce719862c9c83176471fc07702a1386e2c8858500c2018c1688e1a9c7b175c0bd8e3b865e0c8a71cc1811c1538de08780650c721bc430946338de618ca71ac6f90db1078603c81e09b9b01ec6e64e3383ce181c3294e3182662e72717c6fb0d8b1bd43624e2d8ca6029c303862c9c4f176471341e184ca08620edc1db002e0782161c5d7058638ae197831e9c5306bc0f34e2781de0552712c27b1c47029c33286f10c493886069827b0cca17e431280a70776318270fc047012d38761e38c609c37175c05c80bb064938660bd83249c2f02b405783249c2b06cc0f946d580c609a40d981f48c17182c36a4c6998d204d4709cb9d1c230ddc6304e0f8b4638042f34e0d803200ac0ec4c6998d20dd46304e0b8bb2382603b81549b47168c6d143218b46173218fc321017e0c7a308c6f70c221b8c2e64e078bae09b42b180c10645183e3078672837f167c22c85d4837b06f40df85988c1b18343764e019c021bda702c11705a1380e2d185e88cdb1bd43364e018c221b8c2e74dff8b620db42154dfd8b46173a6fdc2770ad137e60dc802c9bef16bc2f44df58df219ba6f9c59f07de116c24e8105083537c61f4840a9bdf12442ef46dd8dba15e2349c6e90d2537b62eb85b50be51a7e37c869e9bd71a7c37c86e29bd310ac34786998df21a626f3c599004e00a427c42178386099c10b4de58b1a15fc6d7421584ca08526f1c6e70dd21aa26f0c5af060e0ae26efc4451bbb0f9c2044ddb802a00a41b24dd98c961bc43324dd78bae177a6e9cdc71ba610ea6eac6cb0c7d374e0be8dc70b7e135a6e8c0b7017a00b20dcc1b7037216626e7c07b173637361e6839c9b970f440624dc9892e0ec26e3c17d09a537161dc83e29b87125c1da4dc1815602e40d44dbf8b3616d42ea4dbd852a36ee05f81a89b73175c5684db780be03740344db580be01a26d9c0df06660a522b0c2610ac136c62c28439155510f621e8589086d13565ca84711735134626a80c109a136be24f85de9b5b099c10c4dab8b9a13fc6d4c6e50d631bd43584da7892e177a6d2c38508f1368e2e685e71b431b8c6cfc6f90ded36762d485ce90af215c1798a809b370fcc1fa802c9b3312946cbc3ed08e53656226845515e5) (q (ReplayFast.packedGroup 6 0x15ac2af4e4f8616050c33d86a70c8d38ae74180a69c4f012411b81b503b1385660c82e9185537de03c86729bc701e4119821a9b73039c0874a0b85d2082a501cab905de27b2459c3ed094a11d233fc5d70cfd1bbe03186f68cff060412f83228cfb0fa4204420380e2082a0a8c8b3057636e46fb897b02a2280c71382028cb30bd417689908cab282c1778acc840717f403b85910b0a05dc7058e510036393c16782d503c619cc11f826f01be0ccc12e829503ea148410186590caa19fc37486ef0cfa0c845918acf060a0caa501c15112f601dc0bb8e0b1ca2009c501415192f617f46dc8e150e3a01dc45982bb0bb216442c2817702a239445fd8199032e398416a8bfd1c5618046f18bf89cc3390c1608bf903fe2fd270ac97b057638540ec8e278bfa16442c28027036638e416a4e1580ee176400a817702a937de2eb8a0f0bae0bbc5684de384ba0a3a4f9c9f3132136e64598db903960bc44c84db992f601dc0e381771ca2382c0138a03014536c617789309407090c12089fd84b608724f9c2ed134d276e17782f514fd19d637a86748c471a9c31149bb81b208e4147497b97ca04cc09b8b7f06fe2fba420c2ef1081242e03a80d904723a12348ce4317c51a36373867c8c13182434646738376098c10e466f84ba07ca32bc6d70cad15f62c2858f024604dc21c42bb8afa19bc2be82bb0bae0c24748465d85f624c22bec2bb14da389c32e87a10ce60b7456787a10bb615f42ec858f032206640d2813702a22af420d897b17dd19ce2ec867317c9197615d87a114da389c2ec8691159e0b7432e8be48d230aec5138db90b5e29b471386911376242c54e49bb88a2069455e469181ee176455a85cf0dca1bd4348890b1be22a72485c10513220bf4420460d8c1a1a5a37bc25d1c291a866f184de85770aec4858e6117ce17643d08c35021a276c35081510bb615f42c786f71896106c54e89bb03362af24ddc5850b1e110c21d8aaa8def176461a810d156a36e42eb86f7157a129c62684d108c226ec16f46f788d21bdc16f46a1821a176455a8db90b1e060c3508c4c93b7176455a8db90b1e03b47058183189a12bc0988db09377043437b8c34921722cc2eb831f13760604192826904be276c4858c0b185207ec5fd49db8bae0aec18f89bb0bfa1bde2ec8ab51b72163c16e86f7159d26ee1978be492f7114454e46f786421b8c37c86f71c06128c350c4af094e2aac6d8845f15790aee15d866f85de25ea15dc2ed0cde0aec3508c3512172f94381c17b1c8638e47288027002a39340ec46a1865e2f9c03b85d90ce705dc0cc815085770bb415d866f85de269a22ec6f50d410aee1778ea11d4a283415d85d913ce16bc339867f0e063a8c2f442bb853e19bc37c86af0bb2279c2d788b305760ae408681e51406147c4fe845d1bee1bec37a86750d420bac17882f3040e11d4485881f048215cc04a84fd069e26ea22ec5d913ce16142c7845c8cdf17644f385af0b0a163c33786f7057617a4086845d894612bc25389db08ba27ca752c5af0bb20bbc4f385cd0dc61be437b8e031d470bcc253881f033e27ca750c5d71d230bbc507445d88ba10e273ac4df1bc6173a373c6e90dcd39ce31680a69cc32f9c2fe8bd09cbf2f3c72dc5fd17c938f637a86909167233c17788b29c37087460e4a6d864e29b470d8db89c77159c5664e2b8bae24c44b483051281389e5368a7e9c3f016c71481e71ce62f82592c32d17c929b62eb8a6d06060c245924a6d8bae29b41828a3c9c370c1c5134bab8aca156a47ac5ad095217a244acc49078a313a38ec0770e39224e0c083248e3b086c10c8027017e382a32ec17701da0552328c1771ca117f60bf8e2682c301dc2ec80ed02c2054a26ac0d71c3d12ce37c86f71c05031e5f0852f17d901ae137806b0cd631a4137858d0b0a15b42b3851b175501ae03585910b0a175c136817b064a194416880c7181607fc0908b8a896313545bf40c783c205ec2c285910bae09b4192806b0ca20b447138e630bfa0c8c1938e1b0bb2227444688930e3e1c7425985630abe03142868565018e06740d38e750fd6135c258813f17e112ce1db83d11cc205042598bf08ca309b42eb817b064a01ac70d81e1058e14642ad856303ea15941db83d1004e38e47318e690bae0c941638323064e2f3c02c8c1b048e034c13f45fd848e092460342c3878e3042050c20117e901ae13780a1058601aa2a3c5190ac50ce617787fe81430284161c26d1c7908362eb8e3a814304cc05040a392620bbc48540a18a8e028c0b4824900b607842ec85d70142255444b893112d207fc747814109662e145bf81af1c160834013801500520384076865d03ba373c5bc86e10a122e542ff8b8f067200ec00740a18a8e028c0508c6903c20b0c71e80b50186194472f8b8503fe17f2328c1e30b1a1614297865103fe2252328c1690bb22df45ca816b073a2dfc0148e0a8a8f31a4124805b03c20b0c47a8e2b1cb607fc099812d16fa2e145bc8071035e038c087863f0d96034c02d862b0ca2029c2a381ec9cb731a40f1858d0b0a225628d88949c57175c1588e2a9ca70834722c0a71c8a196a47ac5d7126a233617789108c03396c7488ba68bf3016c12680a70c52180432786250bf219942eb81af1cda38a4729850d0562233418f88f5064e15041404e9f80f2) (ReplayFast.packedGroup 6 0x14bc1728ab4878f030405985d9073a2f5419e837317a509fe2eb8e6083cf02fc05981ab035e08745e4418f8b221614086827f11820f1c18082b505aa063c3258775105203240be82b50c46039c15a8255018202fc05980570bae22f4174830f03d6079c28681ab035a158c10e8bf917ee309c5d385e312160634520430f82d21764329864f0d4e1b84320867702260c3c25484af146a065452c482982d20ad412a818f0005188e6208c31066628d43118a168eeb09fc46083c7056a04342c8858506020b540c7864b04aa015c0678775105205f4635806f04aa237c61282e91175237e0b480c1017e02cc2ec821d043200ac10f839d1c4a0f14631482980ae095415a818f019e1dd4325806f02ee05a405f80b3117a20a42f183cb1d7120a67108ea7043e08623bac0c1017e175c2b1855f0a1a159433dc8df03d5192e12a817702d2030405f80b30bae2fd470f864b0c9e1bc437086650cee0c3c2f18bf30abe15943428be3019e0a020c7c2b504aa05dc0b480c100ae07fc0fe818f17ea2f945f18bdd0666378c06887750cf62f820c7c1fd03fe0ad40be818f1c8a31041998c30831f02fc2eb88bd05d22fe44ac8333146a290409f84a71052063c51b49599836378c5fd48bd8bb22ee450f43c784fe04340bb80bf02fa29747678be700de0f1c0ff81fd186a30ac19989ba878f05dc7678be704fe386c08685910b0a0b5405f817d14ba230402b88bd186a25641e38c4f0d0a3ac40678dd88d0b03042eb80bf1cc10f1e0bb8be700de386c0868169017e015c2ec825707962c6c7588ecd03d2194c353862d0d0a029c1e380c918922eb42388e91160a14bc60e4b1b84ae015c06780a70c4a18a437886e10cca193c14081e90aca14f42868b1a92b305dc5f3806f1c3605a405680bf0166015c0c683331d62033c1248dd9189e0f2c712821f043230744ac8221175a3a145fe4dd98492030405f85d70ac6157c286856503d2237e6ec8280918304340bb80bf118205f446f8e8d17cd237e03788c1064e09fc08680bf14ba237c0ff81fd1d1a26ee0b480ad017e015c70d8c2b17fa0a3c14a8de3137615ac749821f183a2eb4627824f01920f2c72948df817e04344608a5d04fe030405985db0bb216442c28ecf05aa22f47688249049e3ac460e821d1d2200ac5d6839d076231241d1847111bd3b4670d806f02d2030405f80570bae03441de80a70c521b8432781e90a1a158c6278ecd8a1e311a1e3c0c1016617641ce8c47066e10a41e3836e8db71bd436d8578917b386c0b48057117a3b340f348bd818202fc05985db0bb209241278c2b183a0874748802b175a0e741d88c49074622f2767c10d017e3a32766c6530d4e19046dc4a5d9d1a3132460c32704fe04340bb85910b0a0c0415a82d514ba2fd40be8e451181188e0378255017e02cc02b82e9027e309410e82191d2206ac10f8bb503ce032401780810c46194a460c5d711820c1445d4e4580de09540b480ad017e015c0ff81fd1862300c14782951bc626ec2b5821f184a2ed463581af05d203241df8e4504153b2e0d782e9043e082a5fac17d17e1297615a8a5d021a16142c784a317ea3b2c18284af087e2872765c1771d9610a45f54ecb8bae128c08685850b1e10fc52b4bf594ba175c5dc8305027e062c4174bb98bae28b42538193144109fe0868177018202fc05985d90b2216142eb858f17be3a340be82d5181a305413f82c308e2304c1ce8c11087e00ac214821d180e0ba450e8307155d0b0e2ec85d714ba0c0c1838ab884ff05f460a82c3017e04347468c0d0b22161416a817717be01bc0b480c10166015c2ec85d71772305c2af856517ea301c10e82190056087c1ce8c1308e228d41448c09019e092c13f4a358bb2175c51a8b0b061229da5fac17d182a02fc0868e8d181a05dc5ef85d90b0a175c2c782e917ea2a1453b84af087e29d25fac0bf021a3a3460682510182175c5dc8c170abe15940be8c15058606345fa8c091d930ccc6054bf582ee2f7c0378169015a02cc02b80cf04fe087c1128221174a3a145fa4bb982fa305405f810d1d1a30340bb8bdf0bae178c5dc8c0705d206445424bb982fa305405f810d1d1a30342f18259058605dc5ef806f02d2030405980570bb2175c10e8219005606d410f839d17ea304c2388b0b18160ccc60480cf17713b1e02b81fd00660192334c6170cd1386e05f80b3035606bc70d4ec58a1a158a761cc271bc63012760c251048e30aa75fc2ed15712ee61008e2482c300bc0188ba502c22ee275ec259184d3aee06880a69c6f030405f85d70a8d000e02b80030d4e194c0f38009000a38da001c0570c3619040014e1d8796387272cce5903d529762ec85d714ba0c1450f4eb9814e0c3c3158eb78d9619e2749cde3183a030405680bf0166176c2ec8295137615ac627852f18920e64749839c9d6b3a445cf4eb3878e2f52758cc2b056a2f2a449c5d704be224a757c0e702d601c417482b5028636e459086449d5b29b453f4eab8d4e1982754c56b0ab52fe65fc8c191c9301e4724467b8bae06bc33d830b061e0ba42f18e8317e519ee2eb86770cf61b84353864f0c5a07b4053850d0796387413085629d4f3a9c5f94de3836a378a753c2e9184d393e0b6806f1c9d3a960da823e9d4715ac6d94ea18ad60a52748c075046a0862741c2611cc3))) (q (q (ReplayFast.packedGroup 6 0x17ec31286f10c3a01bc02b8bff175e00cc09f413d80de015c05386270de617ec31286f10c3a2e8c0198bf718262e9419d813c97ef015c28781fd0c452e8e31386f30bf61894378861d00de015c6008ba3067600bc09ec13d0101221e0438e110bae0f44443854784d6151a443c62f11a6237c443400383fe0ad400148df87760ee462c48d38496095460448878c5e0f440b6806f00ae175c05386290dc2193c1bb8c1f0d9b19e41338ec48cf3015c6088c1f185a01e4133821d03fe06ac0f4462f8bae0f44741454981ce0ad474d4087810e2fda1c1cc1518d616342c28c5f0a360c462878ac484a7096c748413f910a02041c1813d827a003a043c0870c5e04fc12983110cd62ee2188c62f010e04fc129837711a5094e0b7806f05d2094c12e831084a70344128820704a60c4670885e30bae15b45698567061b0ddc61642539c3a015c053862d0d4e1b3431586cb0cf2018c70885e306220c34158832704a6018c2a48565052a036437b82410521094e28681f8827f094c09f807b0bb2030c5ee413f81a2021c317813f1c3a05bc037888706ee31a46238c110bf230b2443c13f110d234e7218c46910f05a42eb888386ee311c191832d187104fe317808702de01bc17482511c2203442f18e1d00ae029c31586cb0cf204fc1884881867a03641da413f8bc6175c2c2858d0a362b2c1bb85d71822079446940878c5e021c09f8df7183a390c335413f810e094c03d85d9160a04fc0618265073a237c623413f960a18bc634825302d2175c068813f0c96093412b832318120cb4605413f8bb201ec10e802b07360e7c10c821f0b0a163428d8e1d02de01bc02b80a70c4a1bc430e868b110a2fec1d48e91012a220c25383e30a7e150473f813f1101021e1e9825300f6176404380c3073a00ac443825b043618bc2c285d904a6163428d807b073a0cf41cc8bd30bc6220e2ed85d7076a15b404a8883027e2b44565853d15a5220e2eb888297a731841b98c56910f18bc5e98c26810f034404383d39bee2c12043c62f0602192c2c285d904a6163428d807b1c3a05bc03780570bae029c31286f10c3a0f4c2f18bd30432087410f802b07360e7c043813f15a22b2c29e8ad30ada3a445fd8885805e0212043c39f043e015c05386250de218742c2858d0a36175c0438bfb1d2202542b68883910e221429e888297f70ddc5d74bd38bc618bc2c2858d0a36175c60f8c070a1e0b8c56543d380f601bc2ec8c270432087410f802b036a0e6c602839f1c8e00cc0428bb684a718bc2388c651c3a05bc037805701a2094c12280a70c561b2c33c83d318422f4c624826904be304c61785f983fe17e25e9c47118ca175c17485e317a609746274bd388e22fec63243d398ca175c132825b189215b461785e30ace0b8c569425388e203443178c651c3a05bc037816900ae175c1e98c451842094c05386270c5218ac37986e10d96196c31e864f0cf230ac0318db918920c941588bd29b7331942eb82e90bc61eb406280df189f15b4617856715a530ae12981690bae304c6278c49064a0c8c1588c2a989f304c0d7825302de01bc17485e304160bdc1864c4580ae01e4339821d182606ac0da8257180207f4745862287a718bc1e94c2b80ae38a40ff8c3b065a30ba5fdc2e902de094c2f1831108e2304c15a8a4117f3048c61d462f8c5e2fde1bb8c5e97a70b1c6dc8a409753033c0648ba894bb088c105462f94ba09ac1308245018602d4238816f00de17643178bd317bb0e7419e837706fa314a5e9c0570bae30bc60980d1077a06bc0ff80a70c46189428686f10ab219942b2822304f929760b485db0bb22f4c03d83cf07320e7400f8a5c97a711c45e9462f88e218ba5e9c37718b12ee61bb8c46963708840354b0586ee307a52ec0c5067a035c1da4a599c66029a4ddc0d7018918be1bb8c1f18b2063e03c8267043a00ac2ec83cf073905a6068817706ee2fac1bb8177031e37dc731816900ae18bc0bc817b02fa26ec4ac80a70c4e1bcc321882997aa307c62380e705d2051a317c37702ee063c6fb8e6302d2030405f80b90166015c0bd817d188e26ec4ac80a70c561b2c33c88290c5d29065ec847117ad18be6fb8c1f05d217646308c5f08e2178c62c8311073a0ac431749bb9376094462349bb9bee307a2ffc6e10bfd242e460890a92b30ef462f490b983a094c62748df86e60cf462240c782a2031c5f948c184a23af245ec2b103e50e1e0be817b189900362978211041e002417f814280170944174800b001a051c1c382108c5f00ac0f943c18c5e31841e08c649177189405348299c6e063a3bacec1049630720c7c179031d1a167318be1035e188a33bc68517c5192e325825704b23032325cc1704aa313a1e3c2e31571079e2ec85d7183a30842f1847116c5063e0be818f02ee05a405f80b300ae2f0c5e38bd900de079c75983c7179208740da8bc503fa192c5ed82570cee188c06780c91d6a2f2a33bc50f17a9192e0c78177178605f45ec80b3018202fc1e38bc9043a2f1c0da8bc503fa3acc0f3806f02d2015c2eb85630a1a034431182551d1a2f42311ce2d03d10f1e0c7817d17b23acc5e381e702ee2f0c0378169018202fc02b85d7049e0f1c5ed85630a1a188c0f486530d4e18b475d462383fe1a145e543c7831e05f45ec8177178617641e38bd708e2) (ReplayFast.packedGroup 6 0x9840b480570bb209ec5f5807104a217f40aa80a717aa038431486e10c7a043c2a382b5182119e612a8c06827f01dc0aa801b027d151e003816900ae17645f585fd02aa2f5401380e1021e0ac4337427b800e05a42ec8beb04f6307a19bc00702d217645f68c2104f7395c0aa414582e205d45ec85fd17e1001e0688006827b303463485d90b1a161428d8c470a1e2d7a074c2c3146902960c788de806701e405386250de219945b38623056206ac161821b043e09ea003c00701d20edc05283bb077e31842a3867b185a0efc1dd83b918c200cc2ec8c11188e31640ff818f027a0cda075c2e9056a287a074c377000e03a4075866b11e231a2075c0eb06ee05146238df7000e03a42b68377006617646308c1f0ace0ba455b414581d6001c074856d06ee00cc0a2430d8bb2175c2b385e316d105162c6858518c2146c44340eb800e0c32074c37702d2175c074826d064a03ac1608c3881d7001c61680eb17f619ea075c1690bae09b419282b100de015c1e88c1118be07fc124816f1d3e029c74c8c1e81d30ddc003803300de015c55280e91bee19cc3ba83d117ee311c60f80a705d2189c37986430cb6051c0048a5c81d30ddc0a28377188e0ddc552853b000e00cc03780570bb2175c12580a70c4e1bcc321867905d22ad455c8147001203ac0748683156613bc2d585110db61aea341c683182119e6003806f00ae0ddc552824b014e18a4370864f0cf2307c2eb86cc8cf3001c019806f00ae175c05b80c307a22fdc6088c4704aa07fc05386250c521bc437086650c9e19e4286855b0aca388c140821f058608641588e29183d19e660880571cda19e2552c0071859221e2b385d90bae2da45b2854516c109fe2868baa827b0ba4464400782d2001c09e83b70bb2175c1dd83b912b2135c4438c588017029c0058626827b390c09e800706ee09fc3398c471bee00cc0b485d90bae317c26b8c61110e307c1748ab50fa314bc62c427f86ee09fc623813d000e09746fb8063006604ec0b485d90bae037c06287970fa2178c753427f800e097413f813d9c8604f21e3c5d90bae2ae455884a9154905160b68c46827b0ddc62380071bee04f41bb80330bb231840a28c1f05d22ad42978c5f079a31620a2c5d90bae0f1a09ec0071bee00cc037805707a22fdc1bb8c47183e0ba412880a70c4e1bcc321865b028a051c004813c97ef05b40b78c4c800f390c0034b679cb2029a3e7c28904311a1e09e8144800f001c5dc400b8de61a1a003c007076e0eec1df821118c1001e00580070422192c3e74b6380f2096c06247cf8bb2175c0b484db08460ddc608854917aa10cc1bf8c5c871b01ec1cc400780160f44325800706ee3042003c06f02da015c05386270de61a1c32d86250de218741e680c3016e00cc1bb83d318b22fdc1c683890a5e001c602400b86ee311c0058377006605a410885d90b1a16142eb8c5f18c2146c2f18b6315722d9c3e7853d05d22da460f825b17ff01e410c88eb85160312005c377188e0ddc0198057001623aa1e3c5e3078d23ae01985d90bae317c6088c610bc62ae41748c1f1bc62ffc0fe88ea801705b41db80c3016e01bc1e78c591822095405386250c4e1bc4379861d0c86196c3438bf70712001c0058c05983e094c10c8baf043e02125fbc255016202dc037839f07420e8c6298baf04a6012c60f8ecb01352eb660382531749021e5d68253183900ce068808717ee19cc602866b00653016721803297ef0ddc5fb8c690066390c478c56d0b1a16142eb8c11185a146c0ff856711e100ce1bb8033188d30060538e6b02212fde1bb808704222fdc6168bfb849230425fbc033010e08441bb8c470cf705a402b85d704da0c8c192855f0ac60c9c15885650a1a30b460881ff0cf52f76163832491ef1764479c07b0739220e2b285d715a215045ee40878066021c2c685850bae0f446348377188e220c616856d0cd6159c608851b03fe23c647888f30a8a23da441c1690bae030c019888297bb39fc5634bd38bb601f41d183b10bae2a4454b8545151d00ce0688032976f0ad42978a269747018c12e80c4960b309c1298bb6801b190c32d800c8a8f175c1df854718c10de61bc837318a900ce2ec808700660f3403d8bdc910f01ec2ec839d067a007c1cc825d018a03646e1403380660eec62c83b9006508462eb8e82806700cc128816d00de015c05386270de6190c32d83770422003462c421186ee021c1e98c610ce6084462c46738bae151a108c5d9010e175c0b483d309ae1374019825100de05b402b80a70c4e1bcc32d86250de21a2c1748c11035e08441c28c610ce61a0c2ac85651b891a0e02b850d0c4607fc616467384c219ca2a4c16d00de1522339c3d304fe31821e9c3d118c104f617f820a801b0ba4128816d00de0032019c16d010e01bc019813d066e063c1b7c3bb077e318219bc3bb183d04f62ec85d702d20f3426d842300f60e7419e833700560c0402b8b050ce6063c10e864b04b6029c31486e10d062f4c1b7813d18210dbe02b836f06e6143c6074033910e0efc1e9888704b205b4582803306ee05b40378c1104b2015c053813d80f2189437886650c2630b40ff813d043e086c0da8ec717fd04f612c8e5c806701e40378057014e096c6f182530432087410f81ab027a00cc62c413f81be0312019c6270de6)) (q (ReplayFast.packedGroup 6 0x18bc5f5843f17e210a41708a1c82a3001c0a882610b22161416a85d90b1e0844317843f01d607ac6248c0d188e31345e8842908e2295461a88e703ca2d4c2a68db283d7163c2c2862f087e0ba40b48a4103d6304c62c8c63056a10a450e416981d206940b441eb8b1e161421f8a4108e2305462f82b5143a109c09a8c6682d3176450f83c7182a0ad45ec40eb8b22161416a80030bb22e0c5be8b8d096203aa0a8c5910b0a0b5460e8c21180e2f2415a8bc90bb216142c7862f183e10fc612842908e22952003c151000e25ec090816883cf14bc1c14169800616342c28b83171a2e545ce82e90a5e146c1888b92800f0844001800702c304845bf400787a2000c5fc800702422e6a003ce77076e05440638e63000e1bcc31380a7024211c41e880030bb617645c682e907c22ac409284e6800f0f44090865b0c8611c40018007171904a60948434800f0ba4003868682a3000c0908b84828f309c2c68585183e146c33d81e6818f031c128824f1819031e33c8c1c814311c4620400984c23a82003c009035e051c60984711829000e0018e430142001c0f580028143000c00381691bee031c1968e511c9a028403587030c0102860038003065a19ac0b480c700ee09a40318e410bae0c8c192819d018a0f4416380a1179605cc61840c78006001c0b485d704d20c941638df7014239a400280c6800f000c0b485d9000e01ec1cc85fd02aa00a41ce80c31d19001e00181690bb20e6403b8155004e39542ec839900ee05a40aa8015004e0584001800702a2151c4788e511c9a01ac0ec8600848b1b2c31b40a18006091406880a1065a07ae0f5866a8143091403d81690bb202840aa8029073a030c18640a1848a0584001800700ae16342c28bdf17d62f8c0ff8249014231a428d83c90a1e1a143978e9e848b0344001824502d2175c13483231bee09ec7388003000e2f84123869084f7000c12281690bae09a4191806300ae176413d80771c820554070819d018a0edc1b780a700e201cc19b436f800605a42eb8269064a0ac402b86290dc218f4087800302d2175c13483250582001c72f432d9c86000a13dc003048a05a42eb8269064a0b040038be4848b000c2c88585048a09ec2fe88810cfe224c19682d084f7033c00180070d210916001827b048a0dbc2fe8e8c86df000c0b485d7048a0c8c0038bdf04922c945f1427b86f20dbc13d8547800617f41368e8c86f309ec001830d04ca0de4038807318410de6003815102c2000c13d830d04ca09b44788c6900ae029c31286f10c261f4429785f918250c362fe8e8d000509ee0b0800717c62fb45ef83b903fe001c5f68073000605a402b85d7014e3a7c31480c717c21b84136864f1d0e0c920b0c003000e05a42c885850bae097c1918325065a396c168400380062ee2002c3d10ce5000e13d800702d217642eb8005000637dc2a381eb02c2176403d800702d2015c2c285d70b1e0ddc6308c2d17d6307c06785fd02aa01c4014839d07360edc1e6839f014e15b462f843f0c4a159c18685e30de22d6c34584a507c507ae1e7867280071764002800702d2175c0018161828a0f3426d88f7117a0cf42fe843306f22faa001c27b11a6001c1bb8c2d17d6304406785fd000502860038169079e23dc014833d1c162fa41b98bea800b0ddc62c8775000a0ddc00381511bee31842978c1e800b0ddc36685fd000a05c45ea400584f61dd41bb864b0d9a22042fe8005118230b2002c7750c9609ec1bb86cd0bfa16442c282d50c560ee438e821f00e6176403b816902aa03847208157110217f402b80a70c4a18a437886e10c3a184c31e88870d0600140b08081174a019411b80a0800b01cc02b80a70c521b8432786250de2199430e821f000e05440ff827d1c4a14f4161862303d60e1400281ad056a02145e28237173d1a0e02b8bcb0d063022315c62b18c11aee35d8bda91e330bc60c852f18651dd63ba867304f61dd41bb86cd0bfa22044698c2d182222f4001c00317a92306609800317ad22f600381690bb216142eb858f07a60512440c1691ca22ea23e8c5d900ee05a40aa80ed18322eec58e8c0687a7136c1e984d68eeb09ec003816900ae176405b80bd01860edc1e880d1028a0e642fe8155004e0384076821d0a8e0ddc6168c5917aa2efc03980a70c4a18a437886e10c2618f458e810f117a304231fc51903e9151e760877518310e66003837717d509ee5dc854702d2176c2ec827b0c7e37dc12e813f018e01ec1cc839d11022e8a31fc27b000e05a42ec83770c7e01ec1ce8beb0052055231fc3770a8e192c13d800702a205a4366813f04b631843e885fd18422f240b8862b8bb201dc0b4815501c217f4003815100ae01cc1e2852f180e2f2415a810f0c7e1b2c31580a7019239445d343d388be10ea09fc5d9027d031e00380c684f70edc05e80b70a8e001c0b480570bb203441bb827b028a0f4c6fb88c10d9a17f40aa802701c2307c5ea8071014e19bc31482b112ad0f4e003837704f605142a3864b11e109ee06180b7000e05441e983cd0fa209ea478c0d1076e030c05b816900ae176436685fd02aa009c070821d183e30445ea8071056a1812443c05717b61a0c60b46cd800e2faa35dc52f17911a0e15a810e8cf7309c2878c068a8f2ee42eb82611cc20ddc00383d1028a0edc05e80b701a2) (ReplayFast.packedGroup 6 0x5a408981e9826601e40018b8301a6016c05385670e86189410f86f1043619940da8e8f050105a619a80eb0ada05a40f3c13302f3000c5c282e90a5e38ea0b4c56d0b1a16144788e15159a146c4414113800604cc5c340eb800638c2052c0791c960862043c8d30bae23c46048c191c2a30cc3ce8ad114fe0c1c00686f30c9a3a7461640338006021c0198210810f001c043807904ce086410e81b50486035c0d5801d11a616442c285d7018205e42b182d50a1a03ac13d817d02f2000c5c184b117363a3c5be805b058607a407382b5061d00ce003808700f2099c10c821d036a090c06b801d11a605b403780a5018a0f4473b81ed006604cc05081ea8067099c03c821d036a086410f80030bae2e0c25880d31d1e00cc13f8e2281d7007400b800300d22e1a043c16d0b2216142eb8087017e03042b1850d01d6304c610817902fa0b545eb811318c503ae04380ad017205e40be816903ce09ec07541e7815a02e4001827b170905a600381e702d203aa043c003010e08465ca81331875082e099833483db000c5c381ed1861079e612847103d6000c3334087800e021c1cc8007010e234c0b6806f0bb2175c02d81e707a2135c271825304220ba40d78311043e0c3410586610d4e18b4196c3b91d290c4606d819b1d010c360998c2884a70f442ec85d709b6108c26b84e311a6176c11f83b104a60842163c3851245094e1298bb306ea2eba129c3b905d203341d18549124608940908bca8423308c1ba8c1e83cf016c469816d02d2079c17481af03da0ee406d806f1862034c05386270de6190c32d820b043e3a0426a8157178203940a141e783da30920b4c5db047e0ec40b482e903ce2ed40f6c471026607ae2c88585059a0cd407441e78bb20e8c4918a8b044a11c461841698bb216442c285d7174e309423883a315162cc41848133059a2912043c8d302da01bc0018b83170a2e1c02d80d307720ba40d780a70c4e1bcc321865b0416087c112822116ea2e0403a804909aa035c5bc809701ca055c0a14007800616442c285d70b1e001c0438be716fe2f7c0b48bf317ea128c2f18179026a0b545e18bef08720ad42128a5682d309bc33b4161800605420a3c52f1d5904f602d8eae82270ad4073825500b617642eb82e9035e287c51681ed095e044c32941298bb2289c50f83851431021e0378007018239dc10883c1025231246068c69188e386c19d850f02f22f44073813d0a5e30740438de317fa00dc00785fb0de61a047338386827b0304108813d08e205f462641298b0a001c06082110b1a146c05f80b30b22175c0948c1318ca3a2c0bc82d517ae0ad45128a6714d60ba4182853f184228ec3e78a688253001c0be85910b0a051c16a8007018208442c6851b1cee01bc05f80b30bb605a40948de304a6086410e83b1061a087c0d580e706220cb41bc847107063b24074414782f2001a094c1471849001e00381e702522fcc5ef8bed17ce094c2ed85910b1a161428d8beb0a1e058416a8bc3056a0ec419b416183ce000c0b041e7800e081c0f380871bc62ff401b8c0d00b604a444a8c4900de192c03c825b043a06ac623833b03d62f44073816b001e17ec3798627019a029a0f5c00302422e320f3c16d00de04a400385910b1a161428d81e705aa0b1c6098bd718ca3a2c15a81ea858f176c12983b100f2378c12d8219043e0874037816d058e16142c6851b1cee06ac103831106f20e0c1ccc13318150e0e2ed83b10bae0ad45cf8bd507462f4c287830916710de612982070bae0cdc1c1837917590cde2ec833714b50e0e2eb850f175e0de61d18a4b0a8a294219bca67070a2922188c06f17b62c147618c6101ce0c42163c3c11cee0b1a0f3c129078239dc003807904b6086410f82531bc604841634129800e01e412d821d04a6000c2ed85910b0a163c1d8833707a2079c5f88beb17ce2fb45bf8bdf174204a41d182d5178610fc15a84291485079e003833707a2176c12983b100f2096c10e8207000617642c2858f03ce2e346248087189a311c09483a308e22f4421f842916590cde03c825b043a00742eb8bff0abd079e03781e7000e01e412d8219043e094c6f18e7711be0cdc163436f8852033474d4337842202c403c825b043a007400b8068865b317c6018bb506230cec01b83a3019a021400785ff0c410c362ed83b10bb2175c5208b9f07462a2c598830914890b1e00182c7172904a6013801d0b2216142c78127059a04a408d42c780062e0c5c08b7504aa00dc1d180cd049f38ac04240078b1a161400381e712f605b46248c0d183a31a4297851b188e04f428781411589079e0f38be70c5e05120f3c62f17ed044e35386410225001e001800702a32e340998c34800f16140a8858d0a36093c4bd8591000e0b5417481e718262f5c6328e8b056a28920f3c24f02a225ec2c88585000e0b540b481e70bb216142eb858f07a5079e17481e70bb20c341638a1e861b16142c6851b061a305c2978a6d18160ccc53f430d856a2f545ed86bb06210b1e05880bd0bb6289c1c28a19076209ee01f806883cf000c5c18b7d176e2e720b4c2e90b22161416a858f087e05a423881e718d5093e0a8897b0b22161400382d5183a301c5e482b50b1a161460f851b0cf607ae1718a2482a316442c2800705aa05445f38be117be2f0c15a85850b1e)))) (q (q (ReplayFast.packedGroup 6 0x180e01f809882ff130c1fb824a81df05fc077814c8c0303742ffc0451b6917f60b882b5021d03d60a68e3f01ea092a2fdc49b0bf3167c2ef45f7893a177a2fac497075917ce19f83648be3154416145d58b7e12ec15d40a184c202822bcc189063915260c485488abf0b2416285988a9309b46e545478056077a297c02b06cd142e2cd85de8917044431c8630848b122c18e400f848a003a26ac2b1063912c624d85de891709b416144898b7e0b0a210c50906d1020604084210c410d0624b81a8867f0d0419f8598890f05942ef4485863a0c7c13684838b7e12ec16144218c2e015a169c3e9069a1022165c2cb0b160b4a185c65f1d6e0c2a127c06d049d107e06f8dbc883b01b444240658bb2373a02bc05700c9050e0378142810b01b4042408180da0202088c0590221043e02c810e871301cc1c4408380da020a20dc6e90db9106637486bc87a71ba434d43c78dd219c21e2c6e90d650f0637a8662876f1b8431a439d8de222ea1cdc6ad0d550e66356869c872f1ab434b43958dae1b221c5c6d70d7d0e1e36b86b4865b1be419643838df21b0a1bcc6f90d710ca6379832886df1bcc32443378dbe15e2196c6d90af1003e301800e865317ec00741bf8b7206fa10bc079042d085603c8214862301ec1ca409f80ea027a04dc075013507ce03181f2861f01ec1cb430d80f60e6a0fbc06303ed07d603181f483f3018c0fc421d80f2087210cc0790431086e03c821a859b175c2fb42c78bae17ca161c5d70be10aee2eb85f48527167c20d427f8bb2121213dc5d9090d094e2ec848884971764241411b80c2046a04cc0750131025e03a8096813b01d404e42118b3a142a107c59f0841082e2cf841c83db167c20c41eb8b3e107a0f4c59b0ba9053e03b814e829b01dc0a6415380ee054a0f3c5d9091506ae1c08006831b01e44fe416d877625620a2c16d028905a60218db682c3000c5cd415b80062e620aac003172905460018b92828f000c5c7413f80062e1a094c003170903ae0018b8281d3000c5c040e180062dd2065c00316fd031e0018b8c814f033c58e406989ae13641fb8488800f390c002c069187600140348c34800b00142fe806902ee04ec2c88585059e0aec0038df70bb201dc0aa801b004e07cc1358168800f001409d85910b0a17f403482cf0576001c19a81771ca2176c07583b101d101a60038005000604cc5ca8b8d00e605dc720815b02ae39442fe8003170e2df40658b7516f2092c02c8171006a01a4040861f0de6189c19640698006087c112871d1709001e003825d1bee018c00285fd00ee000c2ec85910b0a05dc72880df02c239040aa813f02b6009c00a83b70cde07d41678333051e146410f806912162e4c5ca8b7d16ea2de402e807302e2033401a83a3049d001e00280770bb205dc0aa802713fa00142fe85910b0a0b5400180c702a2176403b817702aa038472080df1ca204ec15d85fd014e06640758129000e176c1d88147184231945eb8bb100e205c408783bf019a39ba094c5d900ee0554070801b02760aec2fe85db04c203141d883b707a205140748c2117ae2ec46318c5900e20dba074c12901d103ae0758bce82f3000c5c540a7866604cc07480030bb62e0c5ca8b7d056a0e141d880a682d3306c2978c42828f03a435d8385014e0ad4603852f182d04a61c280a681d70ad460540a7825228ba050c56b052500360e78daa800f016402d8bc6800b25ec0028c3501d600160b480070b221614002800d0266048416780a1014e310a050c26b00c616442c282cf0a3207e2006c005001a082a002c16905d200340038df7000617645c38179014200144648a7704e224a411e81b3028d00160018005096102860038147002e02820bcc003170e2e545ce856d02f102866fb80a101ae01d40018b8700c61764135814703662e0411e8221012e24a40c68dcb0961051e13580630c7d02860018b87172a176c2ec823f16ea0894498892907620b1a006c0071bee16442c281e7121605a4006812102660b3c62180a1014f051c61d40a1800e37dc0f3890b02d200340998c3b000e018c0f38df7121605a400685910b0a07b40538241007e048406f8133059e19bc0d580750332064404c8ba3073e0edc05040a781be097403185910b0a0a3c1088333002e07ac337400d85d205b46fb8e6300062e545ce800d0de62e4c313833b014e000c5ce852f078a037c12e81e9051e087c10786610d4e1a241ed838a83db04cc0f6421181be018c03441e783ce001a050c5850b1e04d421d813304a205b40038df71cc617642eb81a503321344740821f1416198435386470d120284414833b071107b603185910b0a1bdc0f5c121059d07a600183331715079e12e85d70a323aa20b4c007000637dc5c281331835029e1e080a700ba1e742978c60800f001c4bd411380f236b2003c00702c103ae00181331719021e13385628067017c0218068800f000c1088033000e15b42c8858501d631a40898087059a0ca42b385d715022c9c1848a3e810f000c74b806f02da001c46980330ada31a41e28087022607a409985d7000616442c2856702460b545be82b514520c145374113822630a2094c5d702520c145284087800e00cc0758c690b2216140438169059a306c0a3c2e9028d05a62b681e718d103ae469816d00de0c9c19a80eb078a) (q (ReplayFast.packedGroup 6 0x1d1e05d80ab00c6017c008801d19261e140ef8c8b03f6326c14a85210e8d290e258872980be32dc1bb8d9289630184258872d148610f4224872894871d7c16e8720896312c42dd87e385b607a2258c7650b36017c00f80110f0a0dd41bf837b02a232b41b484b106cd1e1628f852314860f7c3c281e50fc51f7e14d8a4a8eff343c1008d308ecb018c02f837506fe323a3a3c747039e1dfc0f287de8e8f1d1c0f2876494bb07ec0fe8c9a94b7017c65c850f1965295618082d4949713ac34085b31c6929260308a4587de10ea521c77b03ca1f523afc0bd017207a436b85b509b11c963d882f50ebd1c8639282f50e41290624985de946b321c0fd8c94945b07fc0fe8d189417017c65081ff1ab127f6008801d03bd26ee031806106260b2a4bdc5930b2e07124acc26917b9255e06f83310352138c09c48f18b820b1a475c0d702ba025a473c3450b3105fe248839102fd237e06a8db491a70bd44c948c9879e0d1418748c1872a1a9245ec5bd058522ee1f788958b8e1662157c575055d224e1a8888789da13f2442c1170b8e2202441c5c106260aea440c3f7087d20a61a784fc8fff171c21a466f8a7e13b433785308fa3129c23947b58a7a1da627785308e9f025411f409f8096027a174c2e90f6a1d3a174c76905d21d3a3b4c74f0fa20bbc3b447d18e861c7405a802303e602a403a807903ca1f4412085090066323469b83731a711f4638e87750a4d1f3e1e286d28f6b0bbc391474f8e9e0bf40cc87168e7b03dc157473988ce07a238ec7390e3a1cf23cbc6e90f2d1ece0e685008f5f0e8c1d08cc88e730bc439c479d892e1be219bc3370f370e5c2044767870a36623a5c49f07611bce24686f28e871d0c3b3874b0e730bbc39c477d80ea004c03c802303be09023bbc07500f208fa3bac07500f20a2411f47678e861cf43a5c07500f20ccc11f474385e21c72397c07500ee127408281668e3b0bec3a747138b521732381c49508ae1922380c3091b451be603d807507611bde0e686f589da13fa379c07b00ee12dc13d4325816a02cc03d85d7064a0012378c38508e514d610485348dd301ec03b848f07e2094a370c0130046076236fc38709f91b36009802303bd11d61fb84c503cd046e08d86cd05e60bbc38942e5894e11d208dc6cd004202cc08d812502461b7c17280b3016a066418e42e985de1d2a172c19905d237cc03c807703361b846a582e51a011b8637084510f5e0c0c3bb46e18f660c0c3be42e980f201dc6828d4f05d2359236fc0210166049408d86cd0332048c36b86dd85da1ed2366c6cd0e2e066436cc78905ea1d3a36bc5b903d11b3e2dc846103d11b3617e874e8d97098c0dd81f48d93097435e46c38096026a0e1c1c10386166235fc071048e39ca35ec1b303e91aee27184d881cf039c02c46b981be1ad60bd80c48d67037c0be80c48d5b0df46b746ab82f6097c198831c896712cc37146a789da36aa34ecda90b991a6e1d183a119791a5e2b4860b0dd50e2623883888d23097c147468984be0c72341c5910bbd016602c8c008b6f014428481de8b430604132831c852f036404d4291852e02bc14845618ac20bcc17785a10b6e069433dc199103116de17782f305da1a0c40745a18b6a16ec2b082ed05e60bbc2d085b90af616142db899d101e25bc18488f50df638f422e85df093a127c249899b13321a6c4cf45b785da0bcc17785a10332205440584a906121a722d0c9ad033220922b0c5b50d1216dc17e85a10ac2066442345b78b6a1a240d289970ac2262a2d0c68905fa06640d2883a8ac31a242d082fd05f615840cc87fe8ac3168417e868905ba16dc33d85bb0b7216d40cc88370952158435383348ac3209c144828310861fc40fc854103ca34f469f83d10ac1168634482dd0b6e19ec2dc85a1130e12a40cc880d05fe23ec355833505121a444c986cf0a821a5a355c4a90d4f0c0434ec8f50e020e6c22484de8d2309bc14489930a8215a2344c5bb0b7216d42bd85850d121a4417c82f5101a261c4b683070d3a262c47a86fb1c7a11742ef849d093e124c4c289830d36262234ec69105ea0be40cd880c8d2316d434489810d3a1a4453c469d85fa20c42dc8a750b6e19ec2d0857b0b0a12a435385e50df638f422e869d0bbd1a9e2a28a7e8d3b127424f849314e629c453b869b87ce110c20483a11b311a4634889808d2f367c2f2469185fa066c418468b8932177a344ca8505ea265a343c99705f624d2342c98b05f624aa341c19b13411a0627584fe8cff12a447a84df07361c0233dc98f05fa0bd441f819914f919e624a81ec8cef0fdc13f46738a7e179a338c3f103d919be27e83c50d8d0dae2ec85de86c70d8c00c836a8cd716342ef466780960ea419e83648ccb129c26f4663891e0fc414945739c7a1ac427e8573081119861f38e3d0811197e2ce85de8cb70fc40f54653822e171c21f464f8b8e0b3a326c3ef0415192e25185e48c930fbc149464786b60842321c53f0a6911de25384768c831bb42e7463f84ca0c8a31ec6e50b9d18de08481ea8c6b13d4279802c8c6311442048349076918be03980710a6918b614288ea8c57154c06246298ece0bbc3cd4627851215b2312c07300e2188e276853685d70a7c18482ea88f30fa423c462180ea26ea30fc01503b1187602580988c2f0e34479833d1b85) (ReplayFast.packedGroup 6 0xc0415a82cb0ef50cae6ac8d6306621ec4195868d0ba1085600d80850946020c031872d1a7102f613e8061010a017c07b8138810b006c13e80bd026e02141bf8d5e810b04dc1a089fd04fa006c018805f02a21c9c07180850eca029c30a86330c0e074e055801f002202641b281570bd5021606780310eca07fc05386130c2a18e4744836f0f061f1c042837f19c102160d6801f00220214116839f03a613ec1b34085803a0214559821f044a190410a8d148e4f01841bf8cfc8c8301846788d2701c617f21a0c7c900350c461a085de817b02f44fe8a5a817b03dc3208137017a007c00887650f820d941b386630a120c443e381fd0e621c9c395838506fe36423e0c37f0fa519061998a69068302e4055849f068117ae20180fc8917018c5058d38884b169c21583990c81101e0fe8d1a8037017c13e8ca1084a017c00d85ea82d7171c16a401b80be02e4055801f0022006c201844f080e114c656836502d6299c24b81a905ba1f620b5c01b0806007c008805f080e32b41b2849f14cd006e02f80f70f82006c6388b9102a202ac008816b0132177c02f83ab06f632b20b5c05f003631c402f8b9102a2121a00dc05f00c231f4071801b190605ac2458b1c803702e400d8e088f83110403086630f7a10f425184b509621f0422a87c2884b017c2128b0519660dec58d8cac963b00d40ac80fc96372964533c05f1722299a52cc01f0022125452c4b0580be04dc6504ab78b2607aa212c05f1942018463e85eb084a112422684b10fb12ace11680848c131bac2e846078756177a1f1c60907c509f613e81370c0d2ac663a837719c909f63038ab106ee09f2558c05f025e31d22e7c5a70b9d183630684088c0f29240968606954b017c5cb8a6d82b6177a534c05f14cf05442ef46078c0e0ddc1bf8ce88c0f017c3038c76949329241bb837f1aed296e1be8c50896712cc1904a59892e0d92524c05f19420dd465249fd803e00442cf859d06d1255e58d8128835706ac0aa48eb86e2327a3f4ccb30fa70df46c4476580c61d946a247c786fe34b2396c1ff0e591ca62e5861b865a1b8a303c37518f113a61a484e90a0613f43e944218b26161c21d441d8a5a14ac278821087ab126c324439d803e0044210408380be039c3948ca106fe35dc041827d825e3392041c72901ce017c650837f1aee1d7c6bc806119ee018c69c83d507ae0f841ef84b1017203dc01880e30f8e184c30a861b0c723a2431986070bfa358c0418cdb04fa255c0ae81571a0603f40b584030222108c235427d80c233dc0318d39015601540088d591416092413e821f0136025c1d48d7500e60e740b5815d1a05020e02f8ca1006203dc05c8061003a020c20e8157043e08544ab8d4d044a35623e3c05f1942018c69c8ec71a421e0e28489fc8e531e0c1eb80e70e4204dc39447b98a1208e40ee472986fa0dfc3e380bd0172316c3948d8909a637bc3dc47e58ba218346ef47b980c6351400f801106ce142469681fd0e4d1e0e390837d06fe039c1eb83e1003e004409687e50f060da43dc47e5817a018422d83ef0e52198c6e947838f061f261be837f0f7304dc6c4478386fe13ec2118509026e1e0a382c70507391e0e0318061002233f46a28ce91a5a00c407181ad03fa3b1c30986150c723a241b781110bfa074c0b58d85043e342419788eb1b8233840ab80828e67168c2f2472187ae12c4390844108aa113c22487b90f921f0c24d812d0c911c86073805f0bd704dc659414f812a0ed2073c3df09620dd40738a350fd1039e1b8837700be039c64f805f06e20ddc1ba8137195d039e1bb83d507ae0f843e384b100c6018402f801f00221c841b283690b3a17ac23584230f061f946468ca718f61c2439984c5029e32040b580e68fcb04dc2f5414f8172006c6d7814e8f07017c3c18137194d1e0e00f801106d216741b287c7017a02e43c145eb803e004439083690a1214742ce836506ee0dd41ea83e10f8e12c405e80b900be1ca464585eb0f0737bc26b45eb80be018c64985eb0f0617bc52d87e5146b1a842e8478380c6017c64981ad00c231fc02a8cab058e05c415a82550ad6326c0fd870514b11c861ba87c7017a02e42cf87830e5228d452487d709a517ae031805f1926018463f85c10bd616f42f68a5b0e4232aa524c5bf149128d62cf87c7017a02e426b87d7891e177a3e3c0bd0172017c2eb85d909ae05823c1c4150bf11c2602f806d00e61c2463783a919451c2e02c845b0e151cce12b8249195215ac64a44b189621e0c2e987c708ce02ec055806300be007c00887d7194234e43af83690a461ccc14a8a0a8faf02ec055806300be007c008837706e2323464f83690a461ccc284829514691f1e2e9805f003e004423384610f8e1f5c290852314cd1f5e39687b1017602ac02f87d7052a09dc64a83771ab1299e3ea836906da292e3af8ca08f070b7425884670f05290e27584fc93770f9c6ff478389621e0c521846113760ddc6bc49bb817a02e400f801109b226ec3a383690ebd290e031878586ee34e23c1c4b1017a02e4031805f003e00442308783191a329c64f84d906d226ec3a3478380be0dc4650475f86ee0df46b547478f0a1ccc3964721856a1e0a258c4b114861d7c16e82db0e8e1c82399c52307be1cca3a3c063002200743a383771a8a1e140fe81df1a59))) (q (q (ReplayFast.packedGroup 6 0x1fca55dc3531bb92ace6c283711b052a96223886c950709b42b64a6994b6299e17e82ef0e29296e38882f30e991f462eb85bf0b311f263e887c894b300a4479463789360d7431b4a4985de2a02505c0270052087406188f28fab02fc06087d493fb0bb44c4499187d20254318495985da262a46fc2ed131d22ee4c5885985da268242ac2f510a30bbc53c484b85ea20c241dc2ef150520c61778a8490430bbc53b463188a218c42e8481f8b5e0c1c2f3481b83160312318c49f0dca38f431847f785e6205a008c4ef0b4a00423f5c5b90869106e27785ab08351f761cb86b68fb30f3c13387d5843a00ac47946c78d8e1bf23e9c5930b0e10d23e8c2fd05ea21623e4c82305f226aa3e3c6430b460d02390c6e50ba11a363e387208c0b181434647c785fa0bd442d47c38a7e151450247c1933e266c4d089ab135a1d961f487d10b461d923dcc40906e210aa3dbc3fb0b311ec61a887838ae61b923bfc2fd10a11dee25384b28d5b1ab465247798032077a3b2cdeb0b9902ee1e7856c803b007405d821c8e631cc43a3c2ef05ea29ca398c9850e5b0bb44cd472b85da265a20dc41b09de151429c47278952137a306c3511bbd17ae30685ea8e4b208417c89a88e43209417c89ac8e17075c10846c78dce0c8220dc41b0d8d1c260bb80c48e0f0d7c1da432986521b1a382c25b052917f630385fc8d7f0bcc40746bb93460be440d46b98d720bf417a884a8d73204c17c899a8d1b207c17c89a68d03264c17988208c8316d415d463b9576151456046398c3618ce17e82ef1075186e4c582f310311866309861585de0bf441a461390260bcc4c2460d85fa2102303c2f505fa0bbc418460585ea0bf442a4603931a0bcc40d45fd8bda156a221c4510886277a2f6c2f905da20322f5c99105e6207a2adc80f05e62602087c5a7021d15662cf88ba8a2f097c35c44e982fa1aea26ac49f029d12c616e8738878b06144ac4065800601920c7c06f00e62fb45f5807117c237dc5ef818f17e616342c283c4891717640a980291c7e030447981810009029e28b80a6885f00fc46f440785ba1b3a201c4ef0a6d0f861e8826701890f16287851b0c510ef61f883bb820a07aa1cec2f505de1e1a1a0c6c706671b9c2e6432b836607ca194c3c509fd0c4618988f0856f18a428f876084fb0734340425584ba07e2127c027002a077a10ac1b303ed074e2628676835b0134085410f888e0f9c21740fd892a0a4a040c5b10b4e16b45b9402f805e020206ac0d50c05039e1f8827e819303341df824e80c7168c031408181920202068c77f03fe101a05ec0bd01a21fec0e7880881a3072c0e6881a817b1fac3fb81d10fd902e62ac80c30ab502ae2a085e70dfa0f1c20c82b90aea144a053c5870afe16342c981bd04ba07d200dc04b012d004630d85cc8003006c008800106ee018402f837518fd021624d81ea8107167424b8dd680c738042f240118022000609b800080ab0764108403984063aac35f403587d2183200fc4010b31004600d837700360dd402f801b06e232bc0088a5915490046000801b04fa038c02f83bb002202ec05c803919561354000801b00be09f407183bb002200d405c80ab0352007c03180550c0a05cc390872480c7018c02f8c930176092412b8c9b1d4632e201ac05f172e056c01a403980be02e405580110352007c5cb80631926056c02a8255056a05c4302803587c20f6c18887b6803f01b40378c7302ba3212008c06300be324c02a8333065e326c655824901a60ad40b8860505ae1c1a000c01b04fa018402f8011003a021463d80e314920dc41dd8c9f014e05cc21480bd192a000401a803918de1ee46434001803e000402f808504fa018463d80e31492006c1dd8371193e029c0b98429017a3254041863b0c66018c6468b8902f20154068839d190e06b4194833b19460e9c2ef40d180be018463d80e300c6323405c80ab080603f40ab846503520cc422d82cb193a0ad43bc401f80be0214524801b06e2327c5c48179003e00441b783648003020c31d8633010a017c00d8371193e09f40308c7b01c601b4000870918de0e7c0e940bd80be018463d8063191a007c008824901a601643858709073e0d92053c08500be006c1b88c9f149211040318c8d00c2329c27180e709621f64053877b05960c0425987dd0bde17b465482d10a1e165428d87d4814f12c43ec805f194e018463d8063191a0ad415b8c9d0966172c3ee86e50bde17b43588ca90a1e1f54274851a8107021402f801b06e2327c524844104fa018463d80e300c632342fe8c9d0106329c27180e709621f6425987dd0bde17b4654850f0faa146c2ca84e905a20e1c3bd86eb056e172a042c3770035020e0b984290221006e00d80850ebe021405e808309ca30dc53440838036021413e806119ee03440318d3900aa020c6bc8173077a043c6ac848b0492029c3828612821f021400d827d00c233dc07180bd01a2020c6bc8173077a08540318d39186e017c0a880b901560cc40d4815706560444087842305620d041b7c4150bbd0d0600f801106d21d1c235432b8036021413e803100c233dc06880e300c634e431d8dd50c66186407e8ec708060e74690421580c233dc0318d3900aa0b2c6b18255056a1c1c3024083810a018467b80bd0882018c69c84a30962020c3ec82150656) (ReplayFast.packedGroup 6 0x16740438667067a12741b5830c95ef2bdc57c834115f9310e176863a988321444d04c3b8356177a043c087047a10bc2ce8c398356121a61acabd18670bb46054c318642018c25986ed060a0e6c26f863a810f08d40258095010e15b2617c063096628ec1848b38947728f42a28a3a907720ec4d3c063134e0bbc59cca7f0a8a29f24d3cb39134d2af619084b30dc60c141838d9f144e2e3c512463b8c762af2567cacf0a8a2b2256ac2ed15a918fe10081fb1919021e043856b0479021e2ce8267010e087406083cf005618fc00285f706c90fee2e383fb054e166250fc5e7143e1792081c49d1b3600b408182929807300c17682f51141300e60188a2937f26fc1eb89f6985b059c0c58e0896a30bd44f54b4596a2114c5a24c2b95da2f4e17a89ce952b2a5455049eb93ee27ac2538bd2943f207c1828a21094e287a54ac34d15292c2e2e38e048c132c2c1a6860896170bd44e040358ba22c2c01a860897970c144c54b13822e0b2a017cca5005e337a329c65308d52876182830714392bb65b88aed089e2c4a5b8c45317952d465a8844f16e12c3e6978a2d19291b4e3698b0e98530aa419f49ab90760bd41768994907720ec4d54c27812a1d2a518ca73061228c2515c307060a28aa605ca9507ae2afa584cb09094e2c4a425c84b181520c641889ac95c32b845894c25878e1bf2611c49d184304dc1494c1f832e36d240dc197103530760978166983700040164c19893e0eca60bc4930495305642882ef07ae29c25fecbfd07be303a609c17b0645302606f829497a7304c60486c717a5304e4fb806313f12b861eb8ae098230bbc5464b0f96022c3c57984af06da35e2607cbff13e930364d083d71331302e4fc8c0987ae270253bc2ef14ed2a1647681e516d929de53c8a7714e61d945424c07933e12bc4ce4b598b4a2d62602c99305da26a2601c2ef118530064b7830913012ffe1eb89bc97fb26d41ec89f48d8f1b1c3994b0b9d7e2c2a1c7cdc90c2e0e3c6e64bf589da20a229bc207070214da5e1c4ed0a6110b62d6842c94ab16a434e46d197862fd2304caef05ea27422f4c25901ca393a216c6991b3e0fb4257842d0bd2043452a42238a7e088a123c4ff070e1822111c2230da21ac436286f5044f089c5fc4039848e00e25d6c0d30ace093471147298b521ca25cec5cb1b521bd25c5c64117da134a44ecbad13410ca65d68b8a845708ac17d8b9c84572274488422389da15a4111822b06522fe25e1c2f517852fd65fa89a897f7041423382928da7129c369493f8a8a24fa5fcc4ed0a652fde2a28e7a97eb0bec4a14bf387d22dca5f8c4ef0b6614f45f7c1e50a252fb66f683d10c812fae1e7834311e52306460853097d300ac20049399272266a5f3c7dd0a011b9e27783368d4b1a8c35286e7072a17342b7853297cb16f41634be387f21f425f0c541179d2f7e1fc834697bb0f341c64bdb87f216625ecc53f0d2d2f5e1c0834907592f56025816692f314fc40f46118b46184457842a3879a0c3a150c34d1bbd03ee2d48978801f0a8c150800f01f52f4e1eb89be82d7045c0b54bd187d23692487c01700560d92172c3e905c91916322890e8e0f16bc2f34091893e02443834b4588aa2d125e7c2730d2d02ae2d780aa979711545734b5596ba0fa45a149cf94d627dc22789ce94d7115422989c6889329ac2278455089129ae5aa845314d52d5659d844d168529ae2228b548893112459f4a0f8b4616a42d28a6a80ab00ac00c84f300a9279e50784a713cd2f261e683cf16f12f1e5e389ed094a27825e3c4a9094e274a5e2c9b3094a26c25e1c90d05ee26a25e0c3d11b8d2efe1f787d0977702c42694bb989ea07125dbc0c309a52ed619e830e95e314fc39946d389522bc2199c3330da51a5e34b8320976712bc2f24baf837207625d6c2fb05ea24ea5d5c33d06191fae1f787ea9753041410748f5860e23d23f5c4590fd5243e48789aa974b171427b8598974712741dd4b9f8b2616245cf4ba1893602441ae83b4973f07bc28d4b9d839a22e25cdcda90b952e6624783f103da198c19e804f06cd170e2e18598972b123c1f88051009a07aa5bac38d061a0f3c3138b5e91af13b400688d68683168c1a08b668d3b1a744434b6196ce38bc5c7479b86a22dca35bc79b0d6d20064008b60911f07440e7888e96c32d845ba480185ea0bf4400480985fa20225c9cb650719251622783510811191617a8944876f01441b44143828619141db80fa97172e2c4d04b8f8a8a16ac2f2472985361ca25c6c3530ae52dce5b986950811251617d8944921f0bdc4874b8b85ee241a5c3cb8705ea0bec4a34b8792220bdc4d64b85892e139a5c1c90105fe204a44ec1cf11392e0617f880a86f30de437147b989d616946d54399853616cc196439787320e5c2d683e709521ee25bfcba30ad9285650a8545140d2ce659c89ac96fb39944884b798b6a0b0a400c2fb10012dd63fd82f7101d2dce1c3888696d316942e648e78a7615b21a1c34311cd2d7e015801916bd2d9606180b116c92d9e27785450a612d8617c8b60900b0bec402493985f624e2404c2fb10112d9614780ba96c30bfc47e4b5f868a0cf402a4b5b86ca08425a9c04901312ce62a289a496630bd440c4b2d85fa2682593c117087d2c9640882f913312c7616b83349637170415d4b05839e)) (q (ReplayFast.packedGroup 6 0x6645c3422f845e08841168cd4845f333c1128d1681370c1c182891280ab254402a829d006a0ec401a829d00aa026c28483b481370a7401a819904b6015404d8b5f00f616741da80910a0608bc428834103960bc44c0434185e2230a117c00110a20d042358ccf045e34721a0c5d90682120662488948683214416f8d19045e333204dc51d0eca0e041d84063827e001433580e880ab06645c383410332018c28e809b1862128c5878c310ed2178c02a409b833214741a080631076128c587809a86830664031851d053a00d45af894d170e0a8c1e780c301820c8c2408c3107021da41a085e3110a0152240c5350ffe11ac4258481025a059a240c381090214d432989a690a3315c490409b81362144254809b12b70bbc53a49378332254460682fb126e24ea4a9c0a9016a0a3a47bc59d0bbe176447b838d06ae0ed24a8c2f505da0bdc47d463b860625fa12dc25b053a1f0212dc19904b620c414e80350c760ec212dc199129620c44a68005053a197a10cc25b043122561fb889480d301a413d494d96be0c3a29aca2d094614d2418c0c310611ffe21183f70ffd14d616f853507ee11ac42547ff982e0e0457b86530ffd0a7624e8499053a0664615429d8932066424f849d0926018e28e8062808b011460f4063970e2b5414e86451862178c031494b98a21a42418c0b1051d18ee5af88f280d7078403582250251018e031863a827b361c67f8d471a1604f46a946d38302382230fc0270c3d1a1619e802c8c7718ec342406380c6129c369883105e224124a4c45508a62a6a31dcdfd0dca38f4178894d12920b4c4a8441b861a13cc19e8210853b106c31d8b6f157e256c14e89f68c7718ec707441b929637f470786e31b3e380c25389e505f6254a14ecb55166a2db45ae8209053a106a4a0c2fb1281233617888cc92b3005c0158b5a92af0a24121441b870a106a4a5c94b05e2302a4aac265043918ee31d82ef05e2241a4a5c3d7129520c61eb89828da70bbc17d8c531252129c363466b83c2255a01ac19900690eee71e83bb05de27b44e8834d13810eee5518ab905a62a5a0aec02b004e17647048e390182021e47b8004806b00d4082859d02ba00d424e808703d6163c345415d806a021c0ae83ba896720c417a872a877712742ce866b04210576043803502ba07541dd43bd8002366a1ddc049093a01d400081b39b360eea0aec15d010e00d41de851d036637cc3228b87060212cc26b8955088204dc3b486d2836701240ec83bd0366389c4ac8b8693d7163c2ef49599be6055c2688955026e049462389590da5255624e8ba8877b12741de4035833600d24a9c9550a8a254a4d0c5d90d15193e08b8b0b0c9e24fe13481f48ed31da47078644925709b42b147c18bb2197a01ac03506d71674304409b93d6268202acda3060a0bdc49584a9124d00d604d849f127e015401a80870a3a2e1c1b5876507020eb23b2ca0d14ee1f021b5cb87009207640d981b7085e127c1d6838111e6373406180c1079e0c8c5e9876508d60dac6c18d8506e632aa1b5c36b0bc632e41be8d8e8ecb05ac16f87651456358450fc37d1939026e49f8049006a147404d8a1581b2199a49fc087042205942c6865e8ed30bb417b8c5289af062426b80c306451d9617682f7125624a43b2892480ab00d404380548a6b28b42518c17070214d449f82f1167114d619086e50d8a14d453e876914fd14d619086e50d8a1c0451e853512290d061838305144e0d045124a0d96122c8c5b08b1e86d732dc6c983731b190d1e2d183211b42287a01ac36b09ea00d4047809500ea28341a38c1a941b0dac2828095006a0dac18684f5085e16745068c390479283611a89bf843a099c2b6434789260d1a1b5c087042200d428e859d0c120daa425cd651afa178c6bf46098bb229021a3c3ff02960d1c1fcc2a304a50dae11c8095061a18221a3c493182e09fc187814b1ba100d60cd8c2b0b3a021c28e84f3042208e40b2836b006905260a4827e806b025401a834707f226fc4258ad51862256617a8bc712b10d1e3738346806b025401a49bf937e0a7460549a79062269c25187ff15ee12a462049eb8952279e1eb89b08dcf02ec1c646098dce15b201ac03515aa18244f38acf05de285450649e785ea30c462189e593ce129c2a289e48dcf059457c46098dce27ac3048b5093d727ac1778a9495ab305460646e795aa2d445b78b6d16862d542d586e696a3368c17a8bca95ab2d44304cda300c60bd418284a7131100d64188609006a2b52476c8ed07ae238a043c51d010d30be2e28c490b312af647b868a93db274433e89ec945b2af4617463f8c7e321c5168d0c98b3266c1778a7298ab271c1778a9a98a302bc05683228ccf31342b64087885e021c025866701b2026c1d481ab0f6f127c32f46c38b8e1eda333c0870b3a3144333833d07521b0c05888f70bed24de62a83d7126d31561768c5498af0bbc47e4c5592560f5c4914c49854a3122628cc510ad9314e497854512612506177892a927f24fc4a04c51810e16746284af995f2177a628c04b189a026c24f8c51018603041918c4e98a3012c626809b093e158c1368c4f800a177a626c0af0162158a587c3f7182d18fe31f8b0e810f14240434c49854e00b2623cd511a7a33e4683813d1acd311613581f495f3381c0024087812a) (ReplayFast.packedGroup 6 0x28ae1bf837718b604dc61b4a27809e042a512c33d06d128861828307144103ce079814c943f294c551830315dd28365578a5706062bfa46cc8a3111e2362215c3ed08551d4e17682ef0ea5230605a80a900ea01e414a823e88170f9c223840a82bf126c1ad815e8f5301d403c824081670e14460847280d3176405b80b300f601dc03441d98eee0762231c0b701661ba4231845909a51b7636e87a883cf0fdc0f348718a7e2f3a3acc02b00520aa238cc49b06b62adc323401d8482090c00e8b628e172e6c443466f876a0ec41a483810cdd17762ec8ab48b030d84385457f8482036404c454f89ea07543234489898a1222221c7750e39046e19a892b0ad90186030859b0b3e046c2a784431385046e08d84410af6160421d80610afe17740cc875908a21c622eec57f0b36287c030845110e115fe2cf8a0c8a9f153c08dc12302420dfc5c4406180c2066c0d2860680c3018408d854f8af611042c0843a8237066c0d2811a80c3066c0d28061022e046a030c19b034a018408dc99d05f22052030c441033601840d18193023616742bf857b0b3614a429685dd018a153c5bf851a8887110c4ea454780a2151c1b44a1f85ea2bf2506c2ef153127de2178169047d27b60e6890093bf38d427e487193aa0bd457947198b3621c2030c0610e3117762ee84b909cd21c64ef859b0b3e2cfc07c88708f7b13342f840618af61604030843a8eb3167c43689d501f22cea38cc59f0f7a1c6407c875893cb16cc5f749bf8112090a4d3c26f072917de2cf85f68ae715cc31e452f802e14ba4d0c49b06b607b202ac055005909861e8826092b316fc26782ba92a31244125483b83ca20ea243c59d090d252e0c8831311e20684240494987de24e62e3811708751f5e2cf85d90fad1cce2538732925b24b447d81cf1119021e043833d000924de44984531735245e6ee83e71bd11bc61f686f091ef045c09c455d893a07aa05cc0b90aba0f4415d48c384ce0872442c88512ee072c48b4885839e073447c4851804a0d9a2fcc4950bf1032e24580ca8d8f0e041254543802a150a34bc2ef1265150e014836684c700ac0148c28837706ec13181f2814f029c36482108a67123425b827e8957150c25585e48a2309ac0fc44df894a137a185c59304fe094c1a282a282230ae415e817102210b9e2ec84930a150b862a0870084071a741d08bc2835f14fc2d184ef0642368c3638bcf0dca1bac0ba86c5071614cc288805d05c206ba0d8c2e703620c2c101439589da0e1c1ca869709fd212e2628b0e82ef05dc0a6471f80f201d411d871e81cf123c073483b853e0ae23dac4511ce91d961fb84c5087d0cce19985688d87207c6128de08d6732342878ca08d2f2fe40e382070479198633086e48b4b2adc10841af8a8216943da84ef0a661a5c1e18513035e034c01c46ad812a3062338c49d17f519ae2eb865e8bdb0bd42f64645891e19c226bc5bb05b6135a315c5b5058609b432045e38d6214022bec5bd0aae0b1a26bc46903d103f623280fc8903154431543bb868e0b1c15d833504c309843594347862e0c5406241b384860904141821c82bf01d403d83b28233046421d405598921b0a022c11505a100d601a8055093a19ac0008045006a057c32281d500aa1cbc0eb849d0365057e0228055006a12741ac859d0a12090c2ef86010bb20c340d540558a3a015209ec1771c11015601a8055093e0ed40228035068e015601a804500aa090c11f81b50ec90156022803502be0154322819b02d200d42ce813d0775015602a8499033230cc5704055806a015424f83b5008a00d402a83478a120d1a1ddc46b089229b21a3c49f0b3a090c322828b06be36d414e80270bbe17640bc812d185901560cd8035008a015441d834703aa16742358449077608fc0b48a6c8777378c3b24347808a00d402a883b03aa1d9409ec59d02d230ec2ef88f702f20f342be4055808a00d40ab849900aa0d1c2358449027a07543b281690a121ab209ec13d0c890d1e02a81990932124c0228035109607541dd8ad50eca05a43648509068e2c2c2e38b130b2e135c593434783320c7c1a3853b186a128c2f18a1f0901212e022803510770a743ffc4f512b108ce176830712d904f610f824104861b2c017c601194a348c01781fd1a75015624984990776011401a815f0332126456a805508d6112432281d50eca0a1411986c902791d964df823e80ab066424c8ad505be1d9402a89ce8ecb045c24c8c31094604dc21e46458482090c108828509ea087229ac5c717b50eee5a283bb0e41057e02280350a6a00ac284829c827b126424984d102ae057c0c5812305da0bd4191813d178e262a29ac045006a0d9400b81d7053902060408b58853b09041218285043901561778948808b0664322853500aa110414e859d0eca1a2c022858f0cf11d9602a819912a21d923b4c2ed11f51d9622989388a6b066414e8055126e1104615835b175101162c78293008a04b40bc40558a3a167402a8199006a14d46e18dc906ae2d9455e45358b3a01544d0853480d704fc03580e08a6b06645c9829d0332167457c85350ad91a164e082ef152d015602a829d006a24dc335c35b076914d64a58c4e80ab01540cc8644890335846b885e31ae5096e03d868480ab015412d43418bb21202117c22f1a92335c1148d1c84b7))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3644183d106211ad60d186b495870bbc5614045854e01122abc5570aaa03125e0c31317812f2e3108598944b309c26a805114492f1e07b855c86a70d4c34e4679892a2f1a22bc4570cf12f1e22b84e6827b04f404a83ac964b14fc4d344cb847e06e459240e7899619040c080e68adf112c2b7440d897e10325e0c5c105ae0f3205cc0b9058d0e0e357838317f12ef61de82928c4708243114bb7976e0c72219c4c508650fd60578dba875b1274331829307ea30b21d1c33107590e865de83a3074233625decd6d074a33725d6ccf519de080463d4b7b8e3a0d1a260c4c105752ade2df84cd156d04f624e86630526083c1fa83f3027a2dea5c6c2bb17820b1a1b3c26306cd2dee5bd8366944718dc5114b6381b20a5229ac0d901390006000853487c300041f043bb80020eea016c0010059015600080548f5f00043d74b4380022d8a026c00100990eb600083ac961300045a143cd80020f3252bc00116111ad600086b49447000452b494b8002288a40dc001185d18d600086348d6f00044a5434780020d1a240c0010901098600082608c5b000440d425b8002096a1a0c0010681040e00081028c43000462445178002145a2e7c0010c5915ce00086208a9300042a440c5800203122b7c4a50b9d0a36146856c886716fc21981d289fb0d4c2b9856f0ae21adc27e463d971a18f23efc1cf0fbd1036000879d098218b42b6840d0901099610e88c304ca0b1a00dc01b012e00646e64ba9812a09024d3c60b134e15a25d2c2ef13e52e7e0138be88e432e343904705896e0b0a21cc4c508710e461aa822080ef000404a8b91050a0a2c24f816700ee309c1c8829d004e04f206fc0df0e092e6e0cc84a0815707940554b979a2234cc1008c90972712842ef465b891e196a5c8c09504851b7e34a84eb0dbd2e26690850f1a492e1e24a84e696ff08046494b7b809e2f525bbc2650b0521f61eb83df152521d624e820e90db0c6c4ac470990ea21b4257887c80ef01dc38449b793920d344db49f9978e27e44f14b6f815236d229acd9b03d5015629a80548f5f2d0c105402d87fe0ff4016422d8f5e08b41d28cca83bf010c0ef4b6d835a289c108473985b616ec39c4b6587561872592c04903bd212659282f51091208e17982ef10450f8603c83e096c70cd40d086b493f327e425789d48a630e84298433985fa0bec19c43b1896e22f21d6c2c704c20aea00dc3b100360eb2414c4eb10512d862e084b7057519261f784590c912d7606d803290a3004c4284a8389de2792191c32304be2a0a5adc0290032042a5acc997108e03e45514a3d9bb6289a33cc3ef0cf118ee31d8996922b35542b38d68910303cc6f3814c90930bf44244843896a2e120e9c3f7098a074c2df80ef087119262dc8649037d10ce440843301de19da114c2291229160e2c585830b22165c51e46818d020bbc17e884282a7054c1294b5196a22d564c382f310292d4617e82ef106d2d0e08081070059131e2d584c6872f11141cb4921843e2482035ce4d00d528ce144823c9293116c4a440818b9202020b1c16314651ef62df87bc877f0efc5d64b3b820a308a44ac5d9112902062d1808096730a945d2494781ae1872026c04d1bf11fa63f48375128d1fa63f4837b06fe32b259ac26903f115ce1a984510ae51e0e3c185d093e72cd44f943c7878e0ae241dc5b310751a862a583108b9f1a842e74b35833217aa593c4c90be12c8e2eb85f6963f0c4c19a41c583de0712589c3ed1bfd2c2e27589e49613064c0d1848105860b342b685c10d11144e22f843c881b02341c743b381f210321c9c49107260d5c1d944c789de151428940f581ea09ea0a4c4c702911c0e0e581cd13fd03c607882a88443126c0f6407d80fa0884662443787e21c0c22b84b5023a10da2e1c4f10b852bfe16782d104d206f255cc4eb157112c62da84b0879b0f3415d46498c92047e08f843a95fb0a7c36d4af988322792492c2ef12491b3e16d86ce95ef112c2e74aef83b63a940ef4ae585de2342465c2ef11952b8650982ef15a52b5628c8510959f16f425f8ab78aaa0b0a1e6c33504c20b1a0c1c3cd156d054e0a681530306092a116c7af19f501f603e822119d608b46794abf84d215e255ec3b5092223cc1d74abb8a7e2fe21e1c5bd0575091612282ba87130f0c1c44a3381ae011e023809889ff287451942af8d6219b415784fe95730d4c27e4ab7867a23ca2eac3130ba92ad62c48597059d2a56144833493430fbc4d04a7f888e2aea53bc69d14db0d2426a4a6585e2262a26cc18909b1295e0168d9b06aa157235ac26d0d690ea61d48baa94a7112c2288ae4925717bc49546ef83761bbc12041bd837a07d251bca37197d29061528b9f174909661df82591cf128f60e1821c9473060c15d405f80be03740624a3786ee31b40998cba944712042b6494786e20ddc657492194560bc417b8980922b299458c8303158508a61148a39061229ea114c307060a288a04dc09b122a248418489468137026c48f83031269089651b830914f1088611282290442331a112ccc3044a33b20a4c493029102ce1f680b294570bd417d82ef1241109e1d283a1198101865158a3d148204b409b812316ee2e5c5bd8061084e2e42520ca2b171228f60998a3d026a30f251ec12b177a01840908bcd084e30da516c4bf0be1) (q (ReplayFast.packedGroup 6 0xd344cc82ef14e118c6410899e8b171ea42e789bf018911366f98c5886970a5c2d485cb0dca1ac4447414f8b16230c5bb82c6821f114c22689c2801f18c4007814f0da2004622a844d13a9003e0a785ed0336053c387800f0c621c9a007c0110696003c3b485c905be11ac017c02f0a121352017c095043e055c5c884d50dde00ba008c70f0b920d2c235800f0b52173437186990dca38f431887670efe3774205834901ee0044278821105be2c3c0868371021d00462d487670b9a1b9471e877f054200423bfc9d513620f744ee4767938e26bc1ee89cc8e1f1d9c00785a9029e1734375838b0c62147417c870e8ecf003c2e4885b0696003c2d4814f0b9a1b9471e85c90c621ca428e801105da1d9a008c5a90b9a1b8c34c86eb071626bc4d8801113711d9e2358767070a0b7c6bd8bdd1afa262c25289868ecf271415089d28e5317242498b088d7710bc30082428697053c3688631001e053c1a586bb0e4f2cb41ef87248d7710941ad849b17e91096176887d13150d2e318800f029e17241a584250d751c3e40a881d160a1fb235dc49b05f216a42e686e31b3e206440a88f50cd62092212c49b16110d2e318814f06960be42d485cd0dca117440c881510221f5c3b388168697003c2e4803d893a2c22007c14f084a0d2c17a800f13ae111c4e4400f8b5213b46d5869d007a173437286c50c4a003c0cd88df1386112c4e3434b884a053c1a586310d7616a42e686e50d8a13b43858b9d0c4a00f4007c5a90b9a1b9471e86e305f21ae4387800f10290d2e3938296801f0f9c1a5840b001e0cb2393c4250b52053c2e686e505ea2e740e3870b06921b1427682ed0ed214dc4ce463185ea053a212c14f084a17b422085a90b9a1b8c6cf810503362c8c43a83490d3a18c2212c14f084a1b460cd85ec884b053c2f685a90b9a1b8c6cf8b23084a18c617a89ef13ad109659181050b521c2c1a482f50c622e8c32d83e513f20dc4212463185da0bd44c343298fe62134429414f829e156a156c2ad0de9053e0cd814f14a616a42e586e51c7a0ca45738af305422b6c6ee834909aa2272194c329029e17243938729093e2c2436880950c620f9c1ef8afa8da30f7c3684729829e294c194872712b616a42e586e30d321bac1c586e51c7a0a840088add0a3a2cc2393c5c907ae2b5c24f8b0907be2baa194c14f065216a452985cb0dca2b9c5798b0d07ce13b457e8a78865316a40a7832914a61da42e586e50d8a103404a8ae915ea0f9c3184329829e294c14b85a90b961b9471e86b10dea1dfc15682ef14e6172c3728e3d0c7a102c56c414f9b2a12742e487270e52053c58489ea829f12741ad814f065127ae58883d915b51ca63948b0c8e4f12742cf85c916461c9c01a8bef06b627ac5d14727964616a42e586ed07361ca457a872716312fd60a7876897df0f5c598c3df15bd1ca62d485cb0dca1ac424e84ed0d3a2fd41a48ba307ca1da4394814f13312cb617c8b30909f2cb4427429f85360a7a5d4c2fb13e5216e24f8b0881bf2e4406f8ba8909b13bc0f289e5098e145429d885b06da120c4264b0589de07941b685148ab7181c2ad4a7f84aa14442b6425b89aa096c61349ef940223d44f7499d930a18f44c148d585fa2c12447c5a909da223c0068bf51331223e5fa88d490c7223c46c81cd11f91dfe4ce899914fe266a356c67713490a7e14f898089fb1dfc4d1401187ce16a4008440d973a13b438582b3838e0d2429b401189de00441b685150566043a128c45109f9063625b840c807f00fc73e404184860634120403f802a122c2ed85d9007e010461641b184a206c229bcba90a6e1ab2353c6a713e52186431845108962182543c9370ae21e6a524c321164a1baa492c351069e2a1a480c92512020bc44c2492585f62492469c8d3149226a2469c2ed11a50a5e4c68a7b05de268a11cc239052d2f6e014830e901b2fe440687fa95c722b422888a6901b0bc44064a9785fa1fd2402c2fd1009242617f890891bf114422389d48ffb0bf45f787fc919b237c4d2467785de0bd453e443d97b628ca077c67701de10f2343c8cd0d0d28ae51582f105de23e2515c91305f625b20c4cae306062a5a0c2c189030a10f23b4ca2b12421da447e4bf985fe23ee17988fa97df0bec5c04b6797b608f2584c66b0069198e5848b6681af035c11f40ed81da198a34bc6970cf324341788992897b12f433c4be9923a0bc45144a3784c60d924f4c67d13d1036607c8a36808f03640234513822e144a18cc3190aa623c2552c35915492d9e48482f1131d2c2617d82ef125d1a5e17d86968d8f2d9c25186c695cb2b9445a4aa589e20d8440d40fd877a2c2407e406b80d6001254dc2ed130d2a6654c844b1535256e4ad899c94a7294c579844715cd218e55288628233171c08c4bdb96a608fa587cb5d02711b2636483349343116c4d041a9816203040d444c18b820c6c260498d85da0bd44c64acb891a177a4b2c96505e22b2a129cab50379054e1f7843e82930fdc0a440ed87e2123c0a980ed04a522365ed82ef05f622320f3cb0f01de079a5edc8a105e222225eac59f0bb20fc42cc406b835601aa40dc59f077a206a4edc137024a0b4246ec9db13e50d7645c82f511b90d5624d835d052607b41aa8b0886bb126c1f983bd16120d741074a23820a288a5e7c2f1158d) (ReplayFast.packedGroup 6 0x202c179896c8eff1a043b3c2fd05de18e41ee88328e1f0f7c31c470b8fda1bfe17988a08c3726bc33e89b288ab114c38943b3897a0eca201cb8111f1095e12b85fd0806255c22a844102c7251c0b180ee88ab17f412b8403146606ec4ab842f0ece0a2431e440388aa100c30d83df05fa217a30dc40308aa1c9c17e885c88ab0f5c393840307b20bf443d44038e4e100c4b883d712e9100e39385fd04ae16a42e686e50d8a186c38784550a3a28cc3eb870b040e1bfc4f983850805115638783d908a9186e3b385fd04ae186c4ab8a33051210bc0dd863d83fe04dc31f461b8c3618f41eb861b8e4e186a3b3c7670efe1e1617787f08eff0bf43b3c7270ebf22b41eb88a484af1d9c3af825710051d7e3b3877f07ae1d7a3bfc8fb0ff51d9e17d880c8ebf1c9c17e88068e5305e432f4405832a1012393c1a50bf91c9612183398672203238fc5c90a551c661ec89c08e2720145c1445588aa27d2387c45513691bbe22a86ef100e0bec40c46ef85fe1bba385c45513e11bfe22a89e28ddf0bf4483425785fe0bf447f40c984ae03221d9c67d076622aa36dc379123d12d630086670bfd027604e8c4d09691b2e365863e8dab114c33e46d1965201fc4a746c980ea07fc117871e8d8f12446eb46bf815a2eea35cc45b0c991a763fc88e300fe226a068c0d1191e07ec64c438387061bd234dc3dd151d1a361ee8a908473012411c46698bae070c13245ed862a15f2142c2850ad90de6389837917e114d61ee88c4896b14d42b6433384e60cca194c4b50651179e1fb87d08bcb1b1c5c745af8b5a16ac5ab45a5967e0db45a4455988b236fa0bbcbdb02ed0cfe08981e1058d02e618e80b8830338fc0c08a3883a7074c545401f867e007a04bca15012d03d61e780f4888f2a642238451154d08962ac8a21044903b65cc80ec8aff0f4426d4305860a0c241838a70860b28641828a2e8ab72acc1bd83751b0108265a68209154115665608b150606298a27fc4ff14190f1e2d785e7078e1bf227fc4ff0612287453a454f8afe08f227eca1f14620c141838a1a897b17645654353941e1732043c5db0bb200140438352896b0df41bb8d5c884f109c34d8ce6890b00a41b444218842084221cc4f504210ace159843888e71e1464644578daa1b22110c22102be0ef2226cd4506e2350a21ccd7706ee329221bccb106e232d20ffc43714ba322c0ff8d1c886f34d45bf8d12881b322c1bb8d2c809f013c1b44405834e12021c7c3630fd10a061b1829e80af092402b40cf86ee348202bc0cf03fe0a04334805686a70ed41c6434b9aee0dc46b74329992e0dc464c430d828e0dc40a8429f853e292a159c37f06ea3282104c209129d0a7e3af88ea84b70d445f3860c841718d4310855883a72a242528a8c832f1704382417f8296306a017c02f0b49003e007817f12de0bbc50b417f85ea0526176896c82870fdc2df843881df08442c9820a801f003c46e403b8e320d6c2a7802f83ae0002007c769029200ec01780ef0b52003c2e686e31b3e05fc041814282ff0bd43934149801e03bc0cd82f505da264c1ef898a82870bd439289790d1903be01d800f01de172442d85ec81df1da4017c03b001e17b42d48a77052d007624881d2801f1da42ad819b003a003c01d81430b92268457682df005d00762d4800f007603bc0a181490b9a1b9471e8095093e110460e818b032e00740bf83df160229b433e417f96222644583401d812a05fc0a5801d0122075412d4149934231620a1c03b001e050c2d484fd0d3a0d240a489370d71052622d83ef0441050e007803b0b5205240a1418389da1a7415986f4829316a42e686e50d8a0a7c14b84ed0d3a103420286da828737cc0a18ae88037117c24b8843170a068c00d838e81df1da4077803b0b92216c2ad40ef801e00ec2d4877d01de052422f8329170a064c25184b90b9e15b429d84fd0d1a17941ca86fe82930524007803b01de16a4427844d09fa1ae42288b9d11aa26020a4c00f007603bc22d83ef093607b41a4830d02920d2c0c18b84829316a40a4430d89360fbc0f683490b5210dc0a4c84f09fa115438540ef8b5237cc0cd80ef0b9a1b940a48b0d1606264457441498d6229b444340ef82921df40bf85cf1722071c2d485cd0dca1ac437a829681cb13bc2a289e4807716a418685cd0dca117471e800f01ca117c0cd80ef06a61ae417c82f505da212440b845300750d4e22b8bab06950ca60c985bf09760912077c48d096a03ba186c473061a003c072845f0b521ae4424835309fa114c1a685cb0dca38f433e832907b2215a194c5a90b961bac1c585c905be30fc28e865f0652123417e899e86a71ae42d4835288e7066c072430d81ca003c22b83491be6295427e8359086e0c341a5c5f9097a121400240e5869603942398455165911ce1a580e508aa213a226c2ef0d7d0d2e072800f1be60d2c2e48bd2869703940078df316e1050e46b899a81cb11341a58b2d07ae212201dc3e91be219f45e8838508e600ec072816f028518f61ef89bc889b11341a5842585ea1092226c63d06960bb417a844d1b3a1b9471e872913060f5c16989e28c7b0d2c31e800e889b0d2c007863d05da0bd422689828c7b0bb417a8df3130911362d4863d13190d2e1a5884907ae213a1a5c5a90b961b9471e834b001e11341b586310cfa))) (q (q (ReplayFast.packedGroup 6 0x1dac5e041c5839200e410e83110a762f3426085d5038a073c17787b905fa20fc38b85ed057107160e285a716a907162e686e50d8a071410189f2839300e410e805303921d8c5e0421d840e08743f982a7043a073c164c5a91b5613b42f542c587ba071210ec0ef034a087215cc1a701890a9e02980fb8392180a077c3390072255c07d8883179a0c6407740fb81f6081e14a870a83e30bcc3f640fb867228cc10380fb03e2073c313853b070617aa0f8c1f101f7014c01c83390512180c14e853b0a9627cc1ca86eb0b9a2da407d429d8c4e0ce214ac2fd0f0902ce27780b285070bf41778846807306640d28553007109e617e883283e3014c0e4c2ef05fa20f201cc1990072070e41282f3132d00e604481c303320c843718d9f0dca1b1435885a3043e06944f986f504f207c44528755102226d44de81c905e6184455d8bd9095600e20f8c6b113e6221c27681f084f30c84375822f8512239c1ca421d838a1a041ee86388437263c179881c8417239c3994039895a09e401c41f18d8a1a0429f8530838b2044179898283870664029860282e30bec095c2f1132d04860e7890c8237172429441138eb20d0a044c1990671017622987e480a7048409584f10422014c08d849d020a1aec2fb858f184205e2029c12109e204ac108851d00a6017448785c50082012c089854f047a022414a800903e2146a0b1c36b0bf9047644a83f7023904e625d851282431c7c090811b0256175c2fb87ff090e0a72095c0530ed1048608d85c9006a14aa08ec2c5087d046e2fe805383320474029805d0b9204841448287083a18742ff81a502360f6a08cc3ef02320d841ac820a823b066408e8053088204840b182428243014c0d286ee823b066408e805300ba172412180d50882069422483db022e108208ec19908aa014e0cc80528237107414385ff023a14aa084c49d002a0424616411582e227ca029c05300ba04542788339050e084430e85ff02360476120807909e208442e2859d0b020d6431081b317aa106c0d583eb0385046e19c811509e2084402982870c3a0904141890f0439045602985c906720a2429541138b8a243c6fb88c30a35014e0cc805309e20ce41218947042102ee15281c4813b086c0898a4080a702742e48053007a14aa04ec05d0b9202ec04e40ef82fa15ca05dc2d70a5608f454a83b30872255204ec09d013f0694153409d8572017458f8053013a017415c8335013e068405d8115023612d409580ee8237018c32f811b042210e42c984f3127e1b243d7411b8b3a104c28184170abe04e208ac59d024a04d4031865f081e105457f8595042102ee2c285870592197c10884170bfe105409c409f822615b204ec0bb1299020620d800480a7066402e85c900a608f416b852b0ffe255454a40538b9214ac2e4805d05721ffc10d81a5023611ac58f809d0102167410885930b1a16542c384f315fe045419a83c5024204743648053183502062e4805d05721ffc10d81a5023611ac04f822f0a0628f41a4859d010212d42e581390dca38f419a815b078a157c0ff83e50812224208dc1a500ba172429582d702350a9e387868082371ffc2ce864f0b2e1654153821116da046c25086830c9d046e08b8403096a04e432984c30235100e262888287d7104c2ef43db8882112451e82d711ed0f3643082f3088d0ece4a38242870b0c4c2e083cc85730b5c02ec05d04b306640074257833e003a0fbc2ef125105c617d8db0822327a44e6407f94ca241a02ec25700ba1d9c03f811100ba095c54b85fd0c3605c44ab80d5051201fc088805d0a3a095c3ff81f70b3a172431f82b904b20c8437582fd0716219c072886484b3096459542b98882375c0d281230892050c25042598a3a16745a58b4f168a079425e8b4116ea0e145cb411184ae17f42e481a5139d01fe30d825700ba1ffc2fe817112ae0354088851d0bfa01fc3fa411185fa044203fc28900fd05c612b805d0e25044630d825700ba1ffc2fe88a702221c4a02ec45302e2095c02e861b0a3a1ffc0fb85fd04b20a244ab80d505fa18f43f7425982e201743fe417188a6017430d889f04ae1ffc2fe84030223255c06a811080bb17f412b861b0ffe1c9c02e8a6b101a255c06a875f02230a2428e807f83ee18f202ec7270c36017440887ed0a3a20740f285a913e6114c2e586e50dd638f41c58a83098e14ec412834d1bbe120c40a405d8e4e16a42ce84530b961b9471e805d114a0d341d9405d8bfa186c39382570ffe114c2d485cb0dca38f4375838b0dc637d44f9851d00fe0444541853b0c4e0172088c9b9054210144ec405d83ca13bc54185150a7601742418111069208442c382c7145a0a345bd41119bba10244d8875b0aee0fac15e82b902220f6c0b88b2104b101fe2fe861b0e4e095c3ff84530a3a07dc03f828912ae035431e407f8b52172c375838b0dca38f44f9809d00fe0394484407f9382244450482a100fe07944f0845f19a11c9e393855385de0bf431983d7106510162418553080a0874519440589061c74202461b8d02186c3fd82fd07b225c23fdc3d910551d9e3fd89728c371c9c3b3861a90070bbc41f461b8c360f641ef89b48c37186c2e4841c8c37200c2d483490b9a095c3728e3d0b3a0f6422984bd0c35200e12b83d9135d1fee17e882c8fe70bf417788268f53) (ReplayFast.packedGroup 6 0x174437286b1038e06d637a89f2832306d40c88c0e836b069460241918d0206d40c88a12836b1a042cf81ec835701dc33c419186421b9436286b10b4627cc0c889ff0dea060c090419180ee1a5a0c5c26b0595061e3be8bc082ff03e443c416f8d6632a20b0c1a10322120431341558342155a06dc28906262f3444185c1063205f406d841a829709d413988a28283125c24c827c827f198457b40ff858a2042074c3d11255037e69c837508e604d469d404d8d9a0132065c5b516f215e416340c9812a19ba032c8b705fa1fe201bc4451375002e2bb80058bb6037c0028509046e0ed2002c0df1bee01dc245818f0bb216341cf821f04220d5c35d80cb01d203ac02d8005048603840d580370fb20194709816f019100166fb80eb00b601e42ec839f043e0ea40468235000a055409f83b901a607ec12480ff1c2615240a8816106760e240b7800a81ff14ec2b383bf0ada23a40a088d081bf16342ec80df0482084411e83a9000d037e2ed8509076a1424217830c80ef066404a849f0316024426a874b0df20d5c07f816700ee0754081814b02fe282c061874f030e302203bc07701bd03fe07f81878a46216a07fc4d506ae127c37c80ff0332040c06f417f878a0e4c0bf414f8faa382a06cc0d91591036e6fb8319029e2f344418265067e0b540c381b50ae6255a06cc2ef140d03562d6853f176503462738499170a034413e8b8701aa2e14273849901a209f45ae87e881a32e1c5c280d116ba1fa406ac50906c50346273849901a203540d287c881ab139c2b58b85170e0d8c24c87e901b603546da8243034a064c09984d70026120436b831f0ab613fc11484fd087a073412d40d18a462e145c387ff0a3a311427384990ad608244a38a3d036e090c0ee80d901a222da06cc21711ca1fe434e80d8842f0774068c1ff06ea0342104cb85170e139c24c848d0a3a15ac10886e70fa61fa406a82430266085c1a583a1098e0822085c01300421c6c3dd876f0f8a042c07c8426868b11b426840878bae10bc6da80b11c2e021a166c59d03d90a8e16c8384827b04f454a41ef861220ea0f0c467075a17f20eec40d06fe0dd464441b781b617fa09ec1a105bd040e0eb81d5183503c60db80f0817702ec10886010ad902ee0b4856c813b027419e834501762f7423f866a8177084405d81d5059a0f3c461856b071a0dac06b409d813a0c3a05dce0d129a027615183cf0599023e20b88d91346072c49e406395aa152a000c3f30b8a1f5c000402980a2012c020400187e600a4082809d09f604f422085d10dca1ac43be808f00020d240314001893a07ac000859703de276a04ec4fb03b600e43b440638a02221c0e389f3007200ae17a81cf11b500a63eb8de5013a18dc24e84fb0df20fcc01581030bf600a4613813503ba06ac0314029805214642b68ba30c022cec0bc402989f600ac24e86f90a3615344798029144500ae2cf802b167207bc05d88f30a9a146a05dc005184e078405d409d893a167c27d858f0b2e2e8437c83f3077a07bc04e8beb0a3502765d0849d0df20ef42c7859f184e027405dc1db0175164e17a8d948b0b328c6538471190115de2ce8da68aa714bc2db40ad815e02b418e43d59be60f5430e454f82f605f4320454b9bda2afc5bc45318d1237b2242c0150909144e05780ad063a2e2a27bcb350a2237b227acc8106ee340a1e5ccdb06ee31ba1e4c3cb079235e2104c8690b4a08243688cd2898f111459744c3896a00be24e8105005d0cd625a80408367129c19a4093802e075c04981b2886f10dc1bb837d1b1512d627a81d5042112b62c985810779035e06b8b6689571764248850a86c317042eb859d0a060d821acc59b03db175c6d740fd892a119407e83bd06b207b2243c3f10bb2167c5ca8bae8907120c0fa445f90fe117c5004483973e06f2208c35706be18821b0c36108220d645e5445f81f22d1a22ac1cf13d909c613b8271121907364f981cf08a904860e68121113107360e681d1116911564f981d1112d094e2dd859b04a60b2a223cbcd09a6220a21fc351135d10f61f384450f351086411899505fa211220dc573047d0cde1f385b1066d045e08b8313156a24e220bc4fb10c5104e3e189f2821310bc1da408f811e0422077c1a101dd103e1a8834f15ad101605f80c10ac50fce006800e87d719dc46643db87b60ae6228885510b20ae21edc7470e5a0ae2101cac505e22582081c20302050f1652c8e0887670734446404d809a0e460158778801b066400642b9931611444c2400d8bfa0ae4006849b0b3e0e446eb83838506070a006c5eb07660e0c17e85a909da0bbc00687f08767069419c85eb07220e0c2d483b30c72184c17985cd132e1bac1178681134e14ec29e898f117a128c3da43b38bd6069440c881308a22a1a1cac2fd105d0e4619c83210dd617ac592822f0d010e0e3f987a8866b12a443542c986a21b52162c2ef10650ae615c82fd057209f40e382f30d4e16a44b642b9857209f40e382c90fe50ae640585a904fa071c35342a783ca27ea13ec0390bf90886454890304fa276203fc94100fd07061ad8220829f07040a740bb89ee02ea10ec59f177d080e1f983908393122c44041c58f3a295a077c289087900e60cc8039043a03bc14a8723178103be07781c50efe00e4077821d038a072416286388393)) (q (ReplayFast.packedGroup 6 0x2bc05cc76d05de1e9a057c59b015e182452d40af8b361824533409793320bb44c1405f85de0bd453840118022017c10f833880bf0c843718d9f05f6017c10f807f012e0bc44c4873313e6088c2a289930002198a04bc7d700bf087c03f890108a2031a008c1711242003417d83110a7627cc27680110ba2091c37286c5044d0046220801100a30b5c08b40478bae25241f7859f008e116410b85fb0fd6133c2668649093a16fc334809700a2147c05c80af16ce00242984051918216fc2eb852700a21a242be805f16c61fa42a98240812f175c0d1852300a3132c11e404d96d6079452f4047809a25246f98047001d01366f98420808f16fc2eb894907de167c2fd8669008e090411f81b900a2041c080804d0552047404b82e880a3167c2df85d707de06e435c805106ce141c10e82a900420e8a023c45b0bae17ec0908287008e0f5435c41218bae17ec06b411d8b3e306c154863517c504667528242821701942fe4103842e17f2074c12112b9027608588ba8037006c3de85c100aa2ed404e80a1898a079c3b2409d80aa006c050886d06321ef42eb8509013a197c2c584a106c2046204ec0a101171adc3b440558036015404e814d014205ac04585d70b3a14141fd8103067101560b5808b0a3a006c2e085d70b3a197c02a856d0a0a03a408e84a107de157c0a940558bae05ac32f80a10036022c43687bd0b9e253430f805508ea2524250416b863202843de862c829b13cc5ef408b8036148c0458053062626aa045c2110b2a0c6428e816b03ea1af421c40558da6212c0a6401b8142064c00d808b011a0ce200dc5d70f6e028418c886d0f7a17042eb859d0472017c2e7856b04320b1c24482c300360ebc1af85090a06104402a87d1177210c416082b284731ef411c85090e4908e618c85c10bae167455e83af06862d7c2c1823e814302a411c831306221dd40508b1c847308e42eb87b70bf908e611c85230eea1b8402987db07ae1eea11cc7530db108de03b85fc83b3108c38484a903b106ee0dd82550479085e16e8216846b34b41b88d2a83230644502410d85de2aa2075c29b0b6637d41cc82bd07ca021e086843a8087090c0218aee807f03ac01f8086833b06742a1422985fa200a10bc56103d1082600881a503fb00440fdc19b0bf9004600881990c72112c5a840118b2600420ecc4a510ed074630b8dc8838b120406282c704be15b20dbc2011a41069e0f28a46834715ac6f6825f01950676013802106aa12120cbcbc9061d064e3de886d063203120bdc3090e0d05de24d864882df126432f414f8bb2053a01dc15f007505b60888a10823b171c08e407980f21b220a3c26d050905161448957146610bc3654141950a298209bc50916ca255a094c0e102170bbc05d40e181c222ea07ac2ed0175033e0678c8681c302ec179867a81a3066431c40cd833a05f42ab40c78ba21ec4480403b893600ea05dc98b0176066431940258936009205dc2f514f101ee25b807b07862b3c1d886f30d6902ce2328b5a80f701ec5b08197096e1304379848d033603d435a407b80f602cc05d80b300f61bcc2a886b4817705ec0d284b7091a1c142c4824b0a660c7406181c5033605da059c4b7091a0aec2bd8dd680f7029c25b848d00f6139a053c48d0f8101ee234852480eb191c029406b8fba20a2032c52300690126011801303b1006e5af8dcc800f167400d8523000e125c2ef808316120014024400780ca001c24c85fc80cb001c27284e101a2126414e400780362d74003819f034e2d4c32f85d916ea01aa003c01b0a3a148c003856d00ca0754461866b0cce00d45b340658b3a375c29180351001016e3f48137053d001e00d8b5d0a1214742b284dd1bc615ac05382390cbe17640038e431216051c063812901c203ac5ee83a502da051403880cd00b60f8a012c0050cbd006e29181a50336006c01284e702821f22012c13509ca04dc394401b804a06940c981a30336147403281d107c209843e4859d00a608f400d84bd0afd019601281a50ada01940298075001620c203ac19b032601d42ce84bd09b501d625c879d0b9e006a032c1a503361f22012c1a50326068c01284a309c612ec25b806500ea0b1c478858705be02ec15940758346064c01284a3097612dc032856d097e06943488517031a014c36e40658a3a14ec240879d00a603643f387bb0f9a02cc3e54025834a066c0e2805300ca0aec16185f10d6a0344009802500ea01ec2328365021501960d281c500a6064c0d1819b0a3a161c2e0821114fe0b7c0db80650012120431f873480cb0b7c06f851d01b205bc5c481fd00c905661e584f502b22ac20eecd5b1a4a080465441d1816a02dc2b140978b3a170a024c5090a3a0ed40248096839b221444f888b03a222fa0e5c22b11de257c0e58a008193127c0644195834e06542f68acf018906ae52883dd14dd06464be81e5116904464698111039a175c2ce81dd022207340c882cd0d0106460c881cd0222175c32f81ab1735044633c8a1306421b9471e81cd032227340d5845302220d344de81ed80ee1a020eec68b0d0106ae0e6859d035612f44fa41ab97fe1a040d581cd839a27d40d288d2839b06444e6845113fe09442e889bd0dca1b140e681dd069227cc27686970a6e1a020eec191139a11443c189fe839b06444e6845113fe) (ReplayFast.packedGroup 6 0x220c22387e90a06166423e866a80f3022c0098b6e8067165403c80330152022a03cc5c1000e006c28e859d0b2e00bc22485d7063206f404586e100f2110c4a94075863203144a58bcd106101ce18d817d163500ce01985ff042101260178007003611aa01dc2a9043900be5918338800700bc177802f0076012400180510dda01dc17d81531202249c1668687072e01b60cf80ba809300ec01782ef00920bd40cc8a70809300bc02886e505de000c71e83d90a3a2a7c1508aac8077000c01780510dca38f402482ef04f218641a6803a8093000c01780510dca38f437682ef0672001417e86070c322d4438b8577081602ec1cb8bc116b100ee30c8ddf16a1000e0248339005e0bbc024803b0006126c24a80bb0a3a21f201dc0510dca11740af87930f421e5c3c687170de20be425184af0f12220c3d6400389e201d40ea8049038e00bc2e280510dca19b4256803b0bae16442ec800300a20bbc10486eb0cae01b410281e300a20bbc37182fd106e20e4216884680db0bf43f84049893a17240248b0900ee13c403a802f05de01b428484c2807713c42ce85c5154a00ec2cc406d8f1a0f643d24049805e147402884f100ea0bbc2e286e31b3e121c17d8073124e24c449980d516461a1a01dc59705321cf40f5402f89e2012403a806d0a3a043c017803b052212541ad81090222020c47e888904ee0ca201dc15f09e216040ea8077000a00ec0e080b31035020e088821f02960a44194402f8a3a0444036802f05ee04aa017c51d022200bc38c89f30092043c28e811100da13c403a80510dc6367c578816b0b02075409c86e901f901b604181a5014d00be01786a10222029c2eb8049092a197a017c08302a6175c278804900ea248403680e102e200bc2fe417187ba23fa017c1d50e5e2a94017406d8bae01b20b5c3d911fd054e11b876880930124087c51d0222029e1ef80e08107147408840498106001c088804900a21b8c6cf86e51c7a029c0a9810f136205ac4d9410f80a21b9471e80490106029c0a9800702221b8c6cf81711386274c08782d282e305ac15089c482d703544f9415393c2274415089c082570f644cc4083810617642bb4083800e04440248083001604ac0a984af120a22ac17888710bba15da0a9c007022222a448182f110e22aaa095c12b122104e660389fd095e2a6a041c10f092e012402886e508ba38f404189e113a2280c6ee8bd71b2d020e003811100a21b8c6cf8af113e50126041800702220144375860b02722f9429d856904de175c029816f0bfa01240ca41398bae0c4c036c16f0bf901462e8820912921744036805107b501b609c806d00a306942e88441064217240288b4480db0c84259405980da01620a7c3d10bde13620a6c87d017504c61ef8bfe824304c414f4117842a06ea083c4b512a90206002808082030d3c21f40c788ce085a05cc7e9015f174c14f406f80de0d642e785d707ea15cc2fd824307220edc55e406f8b6a28b40c6806f0f3a153c31580c4808710bc021408d830a2562039c2fb03ed01c608c81de80df02340e8406d80da0bd40a6806d815e01b42e680af0172045c037807300e215c42d485a302021d243ae87710622220c29d84a3018e27ca080c0af0b520bbc3b982ef022e02bc2d18571017201bc03980710f561e543cf8311110614ec25180c78d4a11ea05cc0af018e02e42d4874905de1dca063c0af00da0c8406381010ee1031e057806d018e045a080c0af00da0c840b540c7880608242e840b980da1734057406d822e01b405c86e50326048205cc59d0dca117403780730172031c3d1800701761d3408080db029e1eaa063c6e505de02e42ce86c5015e1724039807102da001c06383110d4214ec0a9862909de14e2063c6e505de038422e806f00e61dc423b80c70eb902e622e86750172041c1778749031e1dc2083c59d00de01cc083414f88ee1e543048170820f1e8c3d58007017611dc3ca860914d1040639d82fb0e9902e6534845d00de01cc591836b01720bbc3c784790f2902e60378073034501b6372845d022e02bc03780730202003403680b9020e0484534814f16460dac17781a2820f1b94057800d0cea041c3c087e10f32063e037807105d5041e03686e50cea041c03780710e921dc4175874c820f0bbc0b880b9029d01b6057800d0dca06e4036873f05e21e62036c6c500e201cc321806d031e1d1439b82cd020d063e17f82fb0e220b343b8406d815e014c0e3818f0d8a18bc1e0806d00e2159c11841b997521d020d1c75708f21d72080c101022d064e362862502a5063e39d82ef0e6d04063728101031e1b9408089f2831f0bbc3cf417185fa1c520a7c59d00ee1a2c3c583dd01750406362814f0c5e14ec188810082d70bbc3d5414f815e01cc03887c6815f02bc0a74153974a1e7a0a7c39d0ea20536176874c82431e641778760820304043d541178f0e0bbc3a840b980e601b403885d9031e02e45d38117176102e6328818e815f02bc05c811d88d2085a08bca0b029d041e17e870c815f02bc09480b9020e1d741778794820f085c2338407020e0bbc08b4107820e1a8c1e986930eb61d5c1f684a5128a00dc15b4117820e1a8c1e986930f1e1e441f484a5128a00dc3cc851f0c51041e037807308f236643df40c78c12031a080c2ef0ee1031e1798710815f)))) (q (q (ReplayFast.packedGroup 6 0x14dc2fe4001821e1da400680510dca1ac400e84fb0dea072c3b4800d00a21b9435886f5038e221c1a486c50072000400882fb0dee04242fa4001821a024c3b4800d00a21b9435886f502161b8c6cf845d003a13ec49682f3017a044c09482ef0e661dec4448b7d05c6000417284548227067c3b4410d81de0ce2085c769001a01443718d9f0dca1b1435882b1003a0c9c085810d021e13b437a81c7007208ac2d1853f0c222aec3398bc3094605d40d88381065a0f9423789510125043e08580a2821b042c49982ef0221042e3b4800d00a21b9417d86b1076606d2084c3810c462282024c2b1060a0622021c4610f7a011c3be85cf0092010c1c740f38a3203ca059c23506ea0dec6944019889a0dd41bd8d40802f11a40cd8102802b005c00a801900fe0aa420080b280c30184089410780c21b1a07fc06106cd03f603081bc81e7018424140f180c219a2077c0610c11036603081c881af018413140d580c236ba066c0611129031603083408187018434540b380c2166204cc0611bad01fe00b801909f101660cc8680801301fc5ae807f00b21424004403780c2177a004c25900fe0164004809906710026059800908b61fa2004c01d04b2002432281210cb500262688437001200da059c5c905be0a7a03fc05900a602cc03b802f04ae01fc1ef86968167016405980530672002c38740b3805e1a02052c491012500be02c800700b217240178055016500be02c80a50b9200bc059c03506710296003805987e6016414b40a180c20a24105860901250276070844f0811024e04e80930c61027617682f51311024e0cc80928133075c0ea85f9064a03f2049c09305de1fda049c83905fa262202fc14d05de2ff202ac05500be024c044c00700f5017e049807b00ee0074044809d11a60f7402f409380f6022400e87310572024a04bc129052e1cc4128805e81271cc414b87210f060d2426a805f80be025a044c19b00a901ee00e876880ab00742fe400f803a003a014c0e107ba025a012c2f505de29c41ee809c8047165c079875907f1008601082170bae0b74092802306260c440c5825280470b740d080210b6a0ba4012802105d2085c01184e3096206840cc854f0b36175c06284c91725009606183ba8047008c320832f0106085a011c641065e085c09a80210c56220c0fc86ab0b6a166c2eb80230a12142c31f8415004a243c014888c80470dbc1b140218a9e17b40108b79110619042aa86ab03420152010c5ed0b6a085c010807b03e6008c163851f065e04d4297829e804717b4010807b03e6008c2da83a3065637dc2a78555019a15cc11d833880f714641884021842e008416c8313024a0b2a010c54f00f637b40aa85b5042e166c2eb8023002600842318743055217cc041c135053d01ee197851f042e04d4258828080ab03143bb8b7a804b10542eb8a36803b069400e80550112024c00e807b00aa02240ea826513ed007600e8331003a0154044866b004a014c11e82430756041a012c0550112075403d866b004a0594132823e804b0074044805503aa0c5c18a866b00b617244aa823f01ae0eac2b98025010611ac3f44083956e14aa00ec07b0112007415d8199171a011c25180830c72114430c4083946a18e203dc0550112016c2de871e80ab066402a811b0b921a84296405d858e0a341a3401d803a02240c3801d00b300340cc80fa80ab003407d401d80aa01ec2e4801d08d6100c244805d00b21244166843280b30164029405d8b7e028202cc5bf0b3a23242f380f10ec900762ce8059080612240a184c503ce007402988c901e2179a00ec2cd003901662ce860900aa01ec2ce86c700ba0bcc02c4073800614aa02cc2fd130a261c02c898280bb0f3407f805d05de02ec41a8837069a04fa02ec813102a01661a6805c80ab123c335403783b21c240d98872803705cc02c400985fa27e2003c05b0106003c004803705de001c04e850900e601540fe801b0a3a058c02886e30d320f5c54581d3151e2c4c5444037800e016c0048083001e014404e86e30d3214240398055003614742fe836b006e0f5c4dc4037806e2c8c2fe403787ae26bc5e280371361020e291805b135501ce02d810a803f01441a940098012006e03b80728013148c28e805b000e014c04c801b010600f401a836b0ffe23b4224846b0bae170418c81f5012607fc145800911e216743f482b30a06376c15f801e81271aec217833480370264003801b01250266291805b05be147453f80530a46147400380df028223b406f80d903ca0f5c527409380ca020e13e852300b61f22039c5fd00b701cc144856d00b61dd416b8b4280e70a242b6805b00e601942ce80b10102001404985df1b6a04dc16b829e81032d9c46180170132046203cc39512fd016e313851d010601e403982670166016c28480a50cbe10141068080814b016c03980650a4604dc70b813c80b70a24041826700b610bc05240b380e6020c1338e191529022e217895681070a2411f8a330a1210bc02d407986d616742ec8def01de16742ec87d70106051c6f7807881072a5416b8a9505ba17642ce836b0bbe04f409b8627096a17642ce8def06d6230c077407992aa39243ff40738eea0582037c10d13b1011616d804480931ef42cd86c700dd00ce2918049000e006c019807900e617042eb859d0ed2) (q (ReplayFast.packedGroup 6 0x9410b8007164e1c7405681c4804b008400081070a46008e1b185d3010500862338000803f16d42eb8061032d004e0008523020e0d8c00980a91b6a02e2003c107000e00042da8523003a2c8c1f8848f01ce0364185827f00462f52003c0010a460d8c00f80070171007e000852306c6003c120842f0171003e00085b50bae03c4007864108fa142a007c107000216d407883f700120cfc1328213001e032c0a785a1015a0ff40cb827b092615ac040400f89560082000c00f0001007600e8521001d007629080008013005c2eb800f01860022008c05b000e022a007c1990019000600089aa801b0004210400980021f22003c42f02d201c2001c86f01f22cf2000c00700020034004894900050036003801d0002001c00f85c9007a024c0048001000e007c013805102521b8c6cf800f001a009403b856f00210096343873308260bbc17d8bf700490046094801105de25240378aad155e06bc555401f803e1f5c003401f8072024c00480510dda0e6c003802712920824332812880130024003c02700520bbc05d83df0002001c00f802905de016c0f683d7152500a60138001003e03842e4800700b600aa00fc01f0229009632e89f2803f003c343801f004e00941ef80ba804b14fc0068871004a0bbc38088f8803f000400f851d0d2d007e012800f001a00a4016802f003e1b8c10189651b3e00d45e78962806b21c429f892f02f62462016c029006a000403b8229043500a601a800f004a001c000800d0052016c03b8681005a17aa014ca0f005e007c37586e3071637d402380530052010448e81ef12d5014e4b3896912360b844984047808e0bc45668be115a1011e00f86eb0716283c0148be905e2014a01ac00f004a009c006802f0069010649a80e5122500d602082ef0176015401a804680ab01545144035806a1a3202ac01f0dd60e2c02380550d1a195202ac03500a7039456940478d362b1a020c5c901c205b44f983dd137200d60d78379035500b60d7837900f100a601a81af0db5009601380250c7200a401283df0d0100ae1ef816c802317240b689f307ba0044342402582ae003c0138029000e0c9c015809302520f7c088812905de2b4c0128a9e8057003c01380290002003401684f100060334015804102220bbc0a6402b8926009c00780690002172403b8411083a0244015404187be04a2016c02d0d2e1a1c33181af17c2028a016c49300d201443718d9f0dca1b1403b805303aa075c094802d07be044432a8ae105de17945634011835e0042014c0070002016c00780650671009622880510dc6367c372845d1c7a0ac46f8877b0e6617a41724007804a00040038768804b009c000876911a617f403b802900ee009201cc00f070500d629e8332805714142e4852b0dc238340628002804f06940fd401d891e176432f8001803a000407d401d833200aa007c00f01120072007c05500f6011c0078027003b0074015c001052d00360008039119600e414a802b008201542e4803515ca003401c82ef0a6901060158039001a172417788c5007a01b201cc00d0b9200e4020870b007a01ce1ef8ae4808300044574039800222bc0068039114a0104036c3dd15c9010602a88b9001a13745718dfd0dc6367c37f87ed1806028444640398dfe1fb4015c0771119009e2e48072801b300c00680e11142067c0f8400d98060bbc036829480030fcc02886e50d620004006802704f90036015858f0bee0032015c3f30002021413e800d020a01040068001010a09f401c80510dca1ac42ae8349110e00ac4f940858072014437286b1001a071c2808349174617f2020c0510dca1ac42808349001a1bd401c81b5055e2f1c302403980a21b94358800d000200e40e38501069201042ae81b501ee0aba020c0510dca1ac40008039004f071c086400d87e6014437286b1004e071c37a800d11b9009e000827d0336000400684fb012d004654782ef1371003602886e5000200e40e385e302020bbc4924001801a0fcc02886e5004e000402082ef155637cc0088a9d06a2178a020c041000221040064001801a0bf41f980510dca1b1427680010d621bd40e38887069214dc4498027010a20d44a48836810b0bbc006402787e601443728e3d0c1a009c00686b1010a03dc15682ef153a0044085865a810b0fcc02886e51c7a18342d38027001a1b143588001055e0bbc00881830fae1852020c2fd0019009e00682ef001a0fcc02886e5004e03dc15781cf021e25244638085004e03dc1f9800d00a21b9427682af01261b8c2d383ed0081021600683f300a21b9401380f700220aba013c3f300a21b9400686b1004e073c089800d004e073c0878085119e13b400681cf07e6252446383e5001a0fcc02886e30b4e0106155832c804f00041f980510dca003408780270d620432013c49b012a046461683b5004e0d2402081c70bc5046604a849b0d6203dc15783b50692221c00841138692221c467410f87e601443728e3d01260b2400686c50d62000402a8a9d1546168c0c18614821b1bd42f5410b8692178a084c49f012a059c01b815d008100460e788ce801b0fcc02886eb000227cc006822f001a0fcc4f980010222292400e805113e6000437286b1110e0d240da81c70d8a13b429b81c2801b0fcc02886e50d6206d40e386c513e6000427688870692) (ReplayFast.packedGroup 6 0xe40108362807302bc14f40338072037c04f8b3504aa144410a804d15ca00cc022809c8167002c058c0af02f20352057c13500ad01361ef809d122900e602680af00720f7c0d38b32815f2b9459b81e5149901361eb83d9009a2b92056c08300ad02a638180e880af022402b40a785ea011a04dc1b71ab1012604782ca808b0f5c022401f803e18ec03240458092026c528402985de0112001c0030d59000601480008093000c02440a58a460002051c00307d50286000800303c1027e27b8000813b000c112409b80060c1204cc003052d025e00188d2812b000c3b44093800606a2048c00307e9023e0018c12801f000c007408d8006026a045c003147502262b08000810b000c20f408388d20002040c5bb000101fe0018a2e80fb000c4ad407b80062b6a03cc003133101d60018ade80e7000c407407180060c7a037c003162d01b600189a480d7000c4d440698006228a033c0031345019600189ac80c7000c46d4061800625ba02ec003147d016e001829080b3174c000405783d2000202ac0031279014e001893a80a3000c4a1404780062c42022c003142d010e0018980807b000c53d403b80062a02018c2a712ed00be16d8000804b000c6014023804e038200fc0030466300200dc00116ba147c2a3829e803310a400d401788c20002008c00306b9002e00185fc800b1cc4001c00105ba066400282950002000c29180168007009400581990a4e000c01788090009000e00585270076008c0cc81db049e151c00881ad003e000c00c804308bd00960058199000a00ec19381cf0a4e00942b2803d03b6093c2a38011051206b46718c9f08ae355c018805701bd00f60008005039e085c6908377026a321a012c001042e0d24012813506fa321a017c00b02890096005852703b6004414f400b8016009200cc019000a00ec0bf8c5480572f9c6ee40038002001401d840700050096000852100b1008e00380178332027a005c3df0002005c06840058002047407080050016148c098400b800204740708005004604c4000803b000a0474070800b07ae26ba005c0010a42001c005811d01c200f410b8441004a000408e80e1000a00f44f38001000e047407082dd000a085c2208ddd0d2a0e1c3d983d71382010c47f40238002002c01d8005007a085c22088a51152229c4578ddd0d2a0e1c0118521157222c2011c001023a01cc070400b800a00ec08089b6800b06640028023006a180a002c001000a0f7c0234005800200bc19c8023007a00144eb89ff1402047400080e105ba010a002c001005e0ce401e82170882148c002800b13ba2814509850b01c216c425480a500560f4c35484de805f000400382dd00821dac151802e8083000400b80a6805f000400384f70322037a012c9d713f628042d78024804700040228351042e1104011850b13e62fcc00940238002047407082dd008a0d440208007007a02941a28023005e35c2011c001008a085c2208351014a19f4347869f0d2a0e1c0208007007a04741a280e105ba148427d803b0a8e0e9c1d58957044222cc09d8135004501160008041008a011e08e80e0808b000401d800713a200f44e182dd0e26010e000821708822a54180867e8083000408e80e107be000401d803d042e11044ee89cd07ce0d445b989f2804b12a4012403d880e000201dc0c7000100e61ef83d911c100d628f80008067327468f82011aa900b624e802c805f129425389e0805b040c000402b86da10aa014c5d302b60dd40a840238b0a0ddc6bc8d0308e235d200fc02319c500366f9800d037e16e422c801e804b0db448b402398ea0dcc6724019833e047400640158926024a009c5d90125003e00383228013127c04c40078012001c193800f16461cc2004c0010a46001c193800f003a0b9c04983e900120a5c1f583510dbe2512004c00901ea001e000852300261df400a82a3000d00560078b230bae035400a840f01de024c39883e9003a00240038019134a2664035809c803300646ef86cf12b5006634a838705de29f455c8a70802b148c14b4013800e1da422182a2801f001c04c800f00660c642e0801d00260054294801911e20c44161831b004600940838363005215b406e80ae80530a3c2b640258012134c35f80b700e9008e004848f08c61afc03a4019801e005400e80330a521ce400c81070045006600e800f006614a439c85c1002a174c0ed8013063200242eb84a101e6060402281350172033c1d58a2702b202f200ac01d001e00cc2e087e30a51004e00e800f00661b3c294400f800e036c2fe4007800216d401280090026001c2eb801d0a46006400a85131b6a02e42eb800e804b0004230808d0026148c0218768803300042da8523003a006422c855907de05dc012811f0c9900962eb819d01fe14bc03f803a803f048c52240198026001c00085b500122e342a78bb70489004e0008443002602c40608bed0d56252a009c0010b6a110c10b85d300ba15ac5a1400f81ae0da2003c0010a9e00042da8025042e018c0f48107003e001c0078523005237b4015802d00260e3c240856b003100b633880ec8033076c2eb842f00ce049c07f855b016600640e6808f056a0c0c116807d124500ae0008025005237b4003852303b6085c0318107001e0ffc1fe83f112f6004c1c78c1b00ce1202014c0010b6a))) (q (q (ReplayFast.packedGroup 5 0xa2007c009002e0d4428684fb0a4e004400a800d0b660a6c27586fb103e01f44ef8089001e0f9432584348023001c00887df07d2004c141401780120a6c01c40098012009200ac6b1148500260048017006a028a004c023001202941ef80968013005428680090a4e001c500800d003225dc0188307103e0f1c37e857515f1005e04c8009812a005c04b800913e6007c064800a803f006c0808009002a27cc29f88870f9e37ea004c017003e009c016800917f900b600b80410d01007e00b8383003600644e8801f089e066c070401f801e00b406a801f00e2312a016c7191425005e00380170e56005200bc019003600bc00a801d005a207c37d86fd0d62106458589cb06a2221c4f940158066009c0708007002e002403982f30085000600085268027004c00a403380ca00cc01b800100d900de0338069001a00640308b0b0d82183c0f7804280670294020806a804300cc03d83d9008d006e010801a805f007400680a2805b0524030402985ea00a2006c545001a0064286865901150036006854513e5003617a802f001a1f7c012400d801e00ec002800d005a01f41f68013006d00ee044800f005e13ac2a283e700fa011428780eb0d5e00ec521404587ce01f41f28089001e13ac14d85ab008a1454360860f010e0af2022c1e500c500ee0068351000900e61a884eb088a0cda017c54105ea0264052802b85de00ea00dc02b005a0a4c2c78036801f01640074001801e04b40078035000200e4297885100b200bc016801b177900e60078059005e00b4096820e805f003c0008133006a01641c7402b825a003a000c00f0266000406a800a80030004007401b8096028200cc02f001d005e03c83dd00d5003e00780270166001c02f400f80ae020c0158207001e015c0578017004200ac00e8125025e024c048808509d2011428c801b156207745d680e3079200e464a8ca71942034c126801880730ddc04d402b801e015c01a802101620d8c01c400f80ae0494057800f053e015c0108363014a017a007c0af053e02bc0bc802b0092013c02282cb016a02fc007804c809f0a942cb808101fa311405a825d0ada01362088526809300ac04082d1059e09a404740458056015c092804880670f7c1eb8074802b005401b402b805600cc00e800b015a038405880a707b23042015c025005600cc00580ad00ae008400e83df009e00d4022804d00b602a468c82f504e1013e00e8424809b042461384d5067a013a022ca2503b500ae02b802b00420012015c033008a009402b801700fa0074220803507be01bc1a881cf00550116019801d07be01aa019c0ad015e02cc01980a500ae) (ReplayFast.packedGroup 2 0x1fa008c0a500ee143415881e5022e003e01f816f0041003617a8008800f001c17d8008800f001c34b802700120bd41ef8052800f00340028009014a001c561400d911a003400c8a2a801b002417d8009000a003415885e101190036006829b03ca1b0c05582fb00aa0294028400580360014004800f0032)) (q (ReplayFast.packedGroup 1 0x15940004005801a001c002800905de00f2003c00700160034012850d014a01dc0088019022e01740f2800e80230064012800d000e002c03b801107b2) (ReplayFast.packedGroup 0 0x401a80050145000600482f500120004001801d0055000e00280028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24883 : (runProg 6 (evenMask 217) (s24883,get4 s24883 0) p24883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s24883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4924,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z5407 u90 90),Z982,Z982⟩,⟨Z2131,Z6380,Z2131,Z2131⟩,Z3322⟩,⟨⟨Z268,(R Z5047 u117 117),Z268,Z268⟩,⟨Z1207,(R Z5518 u93 93),Z1207,Z1207⟩,⟨Z2339,(R Z6769 u28 28),Z2339,Z2339⟩,Z3644⟩,⟨⟨(R u76 Z470 76),(R Z5198 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1553,Z5625,Z1553,Z1553⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7353 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3885⟩,⟨⟨(R u71 Z745 71),(R (R Z5327 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z7769 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4949 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5424 u93 93),Z1077,Z1077⟩,⟨Z2188,Z6472,Z2188,Z2188⟩,Z3375⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1250 57),(R Z5549 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2396,(R (R Z6841 u28 28) u99 99),Z2396,Z2396⟩,Z3735⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5222 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1602 u93 93),(R Z5647 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2697 116),(R (R Z7524 u28 28) u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5345 u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u40 Z1925 40),Z6040,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3018,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4975 u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5442,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2242,(R Z6560 u28 28),Z2242,Z2242⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R Z5101 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z5571 u93 93),Z1372,Z1372⟩,⟨Z2437,Z6895,Z2437,Z2437⟩,Z3792⟩,⟨⟨Z615,(R Z5243 u117 117),Z615,Z615⟩,⟨(R u65 Z1695 65),Z5767,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z7605 u99 99),Z2830,Z2830⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5372 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6160,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121),Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z5492,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2278 76),(R Z6652 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3524⟩,⟨⟨Z387,(R Z5141 u84 84),Z387,Z387⟩,⟨(R u30 Z1449 30),Z5606,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u80 Z2484 80),(R Z7018 u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3854⟩,⟨⟨Z683,(R Z5303 u117 117),Z683,Z683⟩,⟨Z1758,Z5829,Z1758,Z1758⟩,⟨Z2876,(R Z7733 u28 28),Z2876,Z2876⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5389 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6248,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3211,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4931,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5411 u90 90),Z1032,Z1032⟩,⟨(R (R Z2157 u46 46) u58 58),Z6408,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3328⟩,⟨⟨Z287,(R (R Z5057 u84 84) u90 90),Z287,Z287⟩,⟨Z1223,(R Z5533 u93 93),Z1223,Z1223⟩,⟨Z2346,(R Z6799 u99 99),Z2346,Z2346⟩,Z3668⟩,⟨⟨Z484,(R Z5203 u90 90),Z484,Z484⟩,⟨Z1566,Z5630,Z1566,Z1566⟩,⟨(R u116 Z2602 116),(R Z7379 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3931⟩,⟨⟨(R u71 Z751 71),(R (R Z5332 u90 90) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R Z7799 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4953,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5428 u93 93),Z1082,Z1082⟩,⟨Z2207,(R Z6496 u28 28),Z2207,Z2207⟩,Z3385⟩,⟨⟨(R u71 Z318 71),(R (R Z5079 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5554 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2407,(R Z6847 u28 28),Z2407,Z2407⟩,Z3760⟩,⟨⟨(R u76 Z581 76),(R Z5227 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u30 Z1608 30),Z5715,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7539 u99 99),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u80 Z808 80),(R Z5349 u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,(R u57 Z3022 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4980,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z5459,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2247 36),Z6580,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3489⟩,⟨⟨(R u7 Z335 7),(R (R Z5107 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R Z5579 u93 93),Z1386,Z1386⟩,⟨Z2441,Z6909,Z2441,Z2441⟩,Z3806⟩,⟨⟨Z629,Z5261,Z629,Z629⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨Z2850,Z7639,Z2850,Z2850⟩,(R Z4255 u90 90)⟩,⟨⟨Z868,(R Z5376 u90 90),Z868,Z868⟩,⟨(R u7 Z1996 7),Z6188,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071,Z4614⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5019,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1172 71),Z5500,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2287 76),Z6700,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3547⟩,⟨⟨(R u1 Z404 1),(R Z5169 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,Z5611,Z1461,Z1461⟩,⟨Z2507,(R Z7154 u99 99),Z2507,Z2507⟩,Z3861⟩,⟨⟨Z705,(R Z5309 u117 117),Z705,Z705⟩,⟨(R Z1762 u100 100),Z5836,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7740 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4296 u90 90)⟩,⟨⟨Z940,(R Z5394 u90 90),Z940,Z940⟩,⟨(R u57 Z2089 57),Z6264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3234 u61 61) u64 64),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4941 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R Z5415 u90 90),Z1049,Z1049⟩,⟨Z2164,(R Z6424 u99 99),Z2164,Z2164⟩,Z3341⟩,⟨⟨Z291,(R Z5063 u84 84),Z291,Z291⟩,⟨(R Z1230 u84 84),(R (R Z5538 u93 93) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 Z2382 126),Z6812,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3708⟩,⟨⟨(R Z515 u12 12),(R Z5207 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1579,Z5635,Z1579,Z1579⟩,⟨(R Z2634 u52 52),Z7495,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1899,(R Z6002 u99 99),Z1899,Z1899⟩,⟨(R u121 Z2960 121),(R Z7819 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4966 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1099 u54 54),Z5433,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2216,Z6524,Z2216,Z2216⟩,Z3412⟩,⟨⟨(R u71 Z322 71),(R (R Z5083 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z5559 u93 93),Z1341,Z1341⟩,⟨Z2415,Z6860,Z2415,Z2415⟩,Z3776⟩,⟨⟨(R u76 Z588 76),(R (R Z5231 u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u80 Z1640 80),Z5731,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7581 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u1 Z828 1),(R Z5364 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6080,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 Z3032 57),Z4442⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4985,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z5463,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z6602 u99 99),Z2254,Z2254⟩,Z3503⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5112 u84 84) u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1391,(R (R Z5583 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2448,Z6967,Z2448,Z2448⟩,Z3827⟩,⟨⟨(R Z649 u93 93),Z5285,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u36 Z1726 36),Z5788,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2859,(R Z7649 u28 28),Z2859,Z2859⟩,(R Z4263 u90 90)⟩,⟨⟨Z882,(R Z5381 u90 90),Z882,Z882⟩,⟨(R u71 Z2023 71),Z6200,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R Z5510 u93 93),Z1193,Z1193⟩,⟨Z2310,(R Z6724 u99 99),Z2310,Z2310⟩,Z3575⟩,⟨⟨(R u65 Z427 65),(R Z5184 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5617,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7208 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5316 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5852,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u57 Z2940 57),(R Z7745 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4311 u90 90)⟩,⟨⟨Z961,(R Z5398 u90 90),Z961,Z961⟩,⟨(R u121 Z2115 121),Z6284,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3258 u128 128),(R (R Z4907 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4945 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5420 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2183,Z6452,Z2183,Z2183⟩,Z3355⟩,⟨⟨Z295,(R Z5070 u84 84),Z295,Z295⟩,⟨Z1235,(R Z5542 u93 93),Z1235,Z1235⟩,⟨(R u126 Z2390 126),(R Z6832 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3716⟩,⟨⟨Z535,Z5217,Z535,Z535⟩,⟨Z1597,Z5642,Z1597,Z1597⟩,⟨(R u116 Z2646 116),(R Z7512 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4086⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5341 u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1921 u117 117),Z6016,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2964 121),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4971 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z5437,Z1114,Z1114⟩,⟨Z2238,(R (R Z6544 u28 28) u99 99),Z2238,Z2238⟩,Z3422⟩,⟨⟨(R u71 Z327 71),(R (R Z5087 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z5565 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2432,Z6880,Z2432,Z2432⟩,Z3784⟩,⟨⟨(R u76 Z596 76),Z5237,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),Z5746,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2745 u61 61),(R (R Z7590 u28 28) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5368 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6120,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z3047 121),Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5481,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2271,(R Z6632 u99 99),Z2271,Z2271⟩,Z3515⟩,⟨⟨(R u71 Z363 71),(R Z5121 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,Z5599,Z1427,Z1427⟩,⟨Z2452,(R Z6993 u28 28),Z2452,Z2452⟩,Z3833⟩,⟨⟨Z657,Z5295,Z657,Z657⟩,⟨Z1746,Z5810,Z1746,Z1746⟩,⟨(R Z2872 u117 117),(R (R Z7690 u28 28) u99 99),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4278 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5385 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6224,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u126 (R u121 Z3156 121) 126),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5036,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1201,(R Z5514 u93 93),Z1201,Z1201⟩,⟨(R (R Z2320 u46 46) u61 61),Z6744,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z459,(R Z5193 u90 90),Z459,Z459⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5621 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2556 u117 117),(R Z7254 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3881⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5322 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u36 Z1827 36),Z5960,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7751 u28 28) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4334⟩,⟨⟨(R Z968 u84 84),(R Z5402 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2123 121),Z6360,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318,(R Z4919 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4926,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5408 u90 90) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,Z3323⟩,⟨⟨Z269,Z5050,Z269,Z269⟩,⟨Z1210,(R Z5519 u93 93),Z1210,Z1210⟩,⟨Z2342,(R Z6772 u99 99),Z2342,Z2342⟩,Z3645⟩,⟨⟨Z473,(R Z5199 u90 90),Z473,Z473⟩,⟨Z1554,Z5626,Z1554,Z1554⟩,⟨(R u116 Z2589 116),(R (R Z7355 u28 28) u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3886⟩,⟨⟨(R u71 Z746 71),(R (R Z5329 u90 90) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,Z5980,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z7772,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4950 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1078 30),(R Z5425 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2189,Z6480,Z2189,Z2189⟩,Z3378⟩,⟨⟨(R u7 Z308 7),(R (R Z5075 u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1251 57),(R Z5550 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2401,(R Z6842 u28 28),Z2401,Z2401⟩,Z3737⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5224 u93 93),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1603 u93 93),(R Z5648 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2703 116),(R Z7527 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5346 u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u40 Z1928 40),Z6048,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u57 Z3019 57),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4976 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5455,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2243,(R Z6568 u28 28),Z2243,Z2243⟩,Z3443⟩,⟨⟨(R u71 Z332 71),(R (R Z5102 u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5576 u93 93),Z1373,Z1373⟩,⟨Z2438,Z6903,Z2438,Z2438⟩,Z3801⟩,⟨⟨Z620,Z5244,Z620,Z620⟩,⟨(R u65 Z1703 65),Z5772,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2833,Z7608,Z2833,Z2833⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5373 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6172,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3058 121),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z5493,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,Z6664,Z2280,Z2280⟩,Z3528⟩,⟨⟨(R u1 Z389 1),(R Z5146 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1450 30),Z5607,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u80 Z2487 80),(R Z7129 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3858⟩,⟨⟨(R u80 Z689 80),Z5304,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1759 u100 100),Z5831,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2877 u117 117),(R (R Z7734 u28 28) u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4292 u90 90)⟩,⟨⟨Z917,(R Z5390 u90 90),Z917,Z917⟩,⟨(R u40 Z2054 40),Z6252,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3231,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4937 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z5412 u90 90) u117 117),Z1044,Z1044⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6412 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3335⟩,⟨⟨Z288,(R Z5058 u84 84),Z288,Z288⟩,⟨Z1224,(R Z5534 u93 93),Z1224,Z1224⟩,⟨Z2347,Z6802,Z2347,Z2347⟩,Z3689⟩,⟨⟨(R Z491 u90 90),(R (R Z5204 u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1574,Z5631,Z1574,Z1574⟩,⟨(R Z2611 u118 118),Z7392,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3939⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5333 u90 90) u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1894,(R Z5992 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R Z7800 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4955,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1087 30),(R Z5429 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2210,Z6500,Z2210,Z2210⟩,Z3386⟩,⟨⟨(R u71 Z319 71),(R (R Z5080 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1293 30),(R (R Z5555 u93 93) u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2409,Z6852,Z2409,Z2409⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5228 u93 93),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5716,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7542,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4158 u84 84)⟩,⟨⟨Z811,(R Z5350 u90 90),Z811,Z811⟩,⟨Z1968,(R Z6064 u28 28),Z1968,Z1968⟩,(R u57 Z3029 57),(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4981,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5460 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6588,Z2248,Z2248⟩,Z3498⟩,⟨⟨(R u7 Z337 7),(R (R Z5109 u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5580 u93 93),Z1388,Z1388⟩,⟨Z2443,Z6911,Z2443,Z2443⟩,Z3823⟩,⟨⟨Z632,Z5266,Z632,Z632⟩,⟨Z1720,Z5782,Z1720,Z1720⟩,⟨Z2856,(R Z7643 u28 28),Z2856,Z2856⟩,(R Z4256 u90 90)⟩,⟨⟨Z875,(R Z5377 u90 90),Z875,Z875⟩,⟨(R u7 Z1997 7),Z6192,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4616⟩⟩,⟨⟨⟨Z194,Z5021,Z194,Z194⟩,⟨(R u71 Z1174 71),Z5502,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2289 u100 100),Z6708,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3550⟩,⟨⟨(R u1 Z405 1),(R Z5171 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1473 u61 61),Z5614,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2509 57),Z7203,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3862⟩,⟨⟨(R u7 Z716 7),Z5311,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),Z5844,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2911 116),(R (R Z7741 u28 28) u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4304 u90 90)⟩,⟨⟨Z942,(R Z5395 u90 90),Z942,Z942⟩,⟨(R u57 Z2093 57),(R Z6268 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3254,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4942 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1050,(R Z5416 u90 90),Z1050,Z1050⟩,⟨Z2167,Z6428,Z2167,Z2167⟩,Z3351⟩,⟨⟨Z292,(R Z5065 u84 84),Z292,Z292⟩,⟨(R Z1231 u84 84),(R Z5539 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2384 126),Z6814,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710⟩,⟨⟨Z519,(R Z5208 u93 93),Z519,Z519⟩,⟨Z1586,Z5636,Z1586,Z1586⟩,⟨(R Z2635 u52 52),Z7497,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5337 u90 90) u93 93),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1902,(R Z6004 u99 99),Z1902,Z1902⟩,⟨(R u121 Z2961 121),(R Z7827 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4968 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z5434,Z1103,Z1103⟩,⟨Z2222,Z6532,Z2222,Z2222⟩,Z3413⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5561 u93 93),Z1355,Z1355⟩,⟨Z2417,(R Z6865 u99 99),Z2417,Z2417⟩,Z3778⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5232 u93 93),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u80 Z1649 80),Z5733,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7582,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4178 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5365 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u118 118),Z6088,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3033 57),Z4444⟩⟩,⟨⟨⟨Z87,Z4986,Z87,Z87⟩,⟨(R u7 Z1145 7),Z5472,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2256 36),(R Z6604 u99 99),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3505⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5114 u84 84) u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1392,(R Z5585 u93 93),Z1392,Z1392⟩,⟨Z2449,(R Z6975 u99 99),Z2449,Z2449⟩,Z3828⟩,⟨⟨(R Z650 u93 93),Z5287,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1729,Z5791,Z1729,Z1729⟩,⟨Z2860,Z7682,Z2860,Z2860⟩,(R Z4264 u90 90)⟩,⟨⟨Z887,(R Z5382 u90 90),Z887,Z887⟩,⟨(R (R Z2024 u99 99) u104 104),Z6204,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u116 Z3117 116),Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5028,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,(R Z5511 u93 93),Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),Z6727,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u65 Z430 65),(R (R Z5187 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5618,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2541 121),Z7227,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R Z5317 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),Z5868,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2945 57),(R Z7747 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z964 u84 84),(R (R Z5399 u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),Z6292,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3259 u128 128),(R Z4908 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4946 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5421 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2185,(R Z6456 u28 28),Z2185,Z2185⟩,Z3357⟩,⟨⟨Z296,(R Z5071 u84 84),Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z5544 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),Z6835,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩,⟨⟨Z545,(R Z5218 u117 117),Z545,Z545⟩,⟨Z1598,(R Z5643 u117 117),Z1598,Z1598⟩,⟨(R Z2665 u99 99),(R Z7515 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4116⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5342 u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1922 u117 117),Z6020,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4972 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),Z5438,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2239 u99 99),(R Z6548 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3424⟩,⟨⟨(R u71 Z328 71),(R (R Z5088 u84 84) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z5567 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2433,(R Z6891 u28 28),Z2433,Z2433⟩,Z3786⟩,⟨⟨Z599,Z5240,Z599,Z599⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z7593 u28 28),Z2825,Z2825⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5369 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6124,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u121 Z3048 121),Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z5483,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2272 76),(R Z6638 u99 99),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3519⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5123 u84 84) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u76 Z1430 76),Z5601,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2453,(R (R Z6994 u28 28) u99 99),Z2453,Z2453⟩,Z3835⟩,⟨⟨(R u80 Z679 80),Z5296,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1755,Z5815,Z1755,Z1755⟩,⟨(R Z2873 u117 117),(R Z7696 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4279 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5386 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6232,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,(R u126 Z3198 126),Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5039,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5515 u93 93),Z1203,Z1203⟩,⟨(R Z2321 u61 61),(R Z6754 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3611⟩,⟨⟨(R Z461 u12 12),(R (R Z5194 u90 90) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5622,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2560,Z7266,Z2560,Z2560⟩,Z3882⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5323 u90 90) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5962,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u121 Z2949 121),(R Z7755 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4342⟩,⟨⟨Z971,(R Z5403 u90 90),Z971,Z971⟩,⟨(R u121 Z2125 121),(R Z6364 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319,(R Z4921 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4927,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5409 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2138,Z6400,Z2138,Z2138⟩,Z3324⟩,⟨⟨Z270,(R Z5053 u117 117),Z270,Z270⟩,⟨Z1212,(R Z5520 u93 93),Z1212,Z1212⟩,⟨Z2344,Z6775,Z2344,Z2344⟩,Z3649⟩,⟨⟨(R u76 Z479 76),(R Z5200 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1557,(R Z5628 u117 117),Z1557,Z1557⟩,⟨(R u116 Z2590 116),(R Z7358 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5330 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z5984,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z7778 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4951 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5426 u93 93),Z1079,Z1079⟩,⟨Z2196,Z6484,Z2196,Z2196⟩,Z3382⟩,⟨⟨(R u7 Z316 7),(R (R Z5077 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5551 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R Z6844 u28 28),Z2402,Z2402⟩,Z3738⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5225 u93 93),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1605 u93 93),(R Z5649 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7530 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5347 u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u40 Z1937 40),Z6052,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u57 Z3020 57),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4977 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z5456,Z1129,Z1129⟩,⟨(R u36 Z2244 36),Z6572,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3445⟩,⟨⟨(R u71 Z333 71),(R (R Z5104 u84 84) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R (R Z5577 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2439,Z6905,Z2439,Z2439⟩,Z3803⟩,⟨⟨Z623,Z5245,Z623,Z623⟩,⟨(R u65 Z1704 65),Z5773,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,(R Z7614 u99 99),Z2836,Z2836⟩,Z4251⟩,⟨⟨Z859,(R Z5374 u90 90),Z859,Z859⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121),Z4584⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5016,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1169 71),Z5498,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2281 76),Z6672,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3545⟩,⟨⟨(R u1 Z392 1),(R Z5155 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1455 30),Z5608,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u80 Z2493 80),(R (R Z7130 u28 28) u99 99),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3859⟩,⟨⟨(R u80 Z693 80),Z5306,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1760 u100 100),(R Z5832 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2878,(R Z7737 u28 28),Z2878,Z2878⟩,(R Z4294 u90 90)⟩,⟨⟨Z926,(R Z5392 u90 90),Z926,Z926⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4938 u90 90) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R (R Z5413 u90 90) u117 117),Z1046,Z1046⟩,⟨(R (R Z2162 u46 46) u58 58),Z6416,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3337⟩,⟨⟨Z289,(R (R Z5059 u84 84) u93 93),Z289,Z289⟩,⟨Z1228,(R Z5535 u93 93),Z1228,Z1228⟩,⟨(R u126 Z2377 126),(R Z6808 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3696⟩,⟨⟨Z493,(R Z5205 u90 90),Z493,Z493⟩,⟨Z1577,Z5632,Z1577,Z1577⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩,Z4055⟩,⟨⟨(R u80 Z787 80),(R (R Z5334 u90 90) u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1895,Z5996,Z1895,Z1895⟩,⟨(R u121 Z2958 121),Z7812,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4956,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5430 u93 93),Z1088,Z1088⟩,⟨Z2212,(R Z6508 u99 99),Z2212,Z2212⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R (R Z5081 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1305 30),(R Z5556 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2411,(R Z6856 u99 99),Z2411,Z2411⟩,Z3763⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5229 u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1637,Z5717,Z1637,Z1637⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7548 u99 99),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5351 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6068,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u57 Z3030 57),(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),Z5461,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2250 36),Z6592,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3500⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5110 u84 84) u93 93),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1389,(R (R Z5581 u93 93) u117 117),Z1389,Z1389⟩,⟨Z2444,(R Z6949 u28 28),Z2444,Z2444⟩,Z3824⟩,⟨⟨(R Z646 u93 93),Z5270,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u36 Z1723 36),(R Z5784 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2857,(R (R Z7645 u28 28) u99 99),Z2857,Z2857⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z877,(R Z5379 u90 90),Z877,Z877⟩,⟨(R u71 Z2018 71),(R Z6194 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5022,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5505 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,Z3564⟩,⟨⟨(R u65 Z418 65),(R Z5176 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5615,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2512 57),Z7204,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3863⟩,⟨⟨(R u7 Z719 7),(R (R Z5313 u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),Z5845,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7742 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4307 u90 90)⟩,⟨⟨Z943,(R Z5396 u90 90),Z943,Z943⟩,⟨(R u57 Z2095 57),Z6272,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3256,(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4943 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R Z5417 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2173,Z6440,Z2173,Z2173⟩,Z3352⟩,⟨⟨Z293,(R Z5068 u84 84),Z293,Z293⟩,⟨(R Z1233 u84 84),(R Z5540 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2386 126),(R Z6829 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3712⟩,⟨⟨(R u76 Z522 76),Z5209,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1588,Z5637,Z1588,Z1588⟩,⟨(R Z2637 u52 52),(R Z7505 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u80 Z794 80),(R (R Z5338 u90 90) u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1919,Z6008,Z1919,Z1919⟩,(R u121 Z2962 121),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4969 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5435,Z1105,Z1105⟩,⟨(R Z2236 u99 99),(R Z6536 u28 28),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3415⟩,⟨⟨(R u71 Z325 71),(R (R Z5085 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5562 u93 93) u117 117),Z1358,Z1358⟩,⟨Z2428,(R Z6866 u99 99),Z2428,Z2428⟩,Z3780⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5234 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5736,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7584,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5366 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6092,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z3045 121),Z4464⟩⟩,⟨⟨⟨Z88,(R Z4987 u117 117),Z88,Z88⟩,⟨(R u7 Z1146 7),Z5473,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2259 36),Z6616,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3510⟩,⟨⟨(R u71 Z361 71),(R Z5116 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5586 u93 93),Z1393,Z1393⟩,⟨Z2450,Z6978,Z2450,Z2450⟩,Z3829⟩,⟨⟨(R Z651 u93 93),(R Z5288 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,Z5800,Z1743,Z1743⟩,⟨Z2868,(R Z7688 u28 28),Z2868,Z2868⟩,(R Z4269 u90 90)⟩,⟨⟨Z897,(R Z5383 u90 90),Z897,Z897⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6208 u99 99),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R Z3120 u128 128),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5029,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R Z5512 u93 93),Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u65 Z431 65),(R (R Z5189 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5619,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2542 121),(R Z7238 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩,⟨⟨(R u7 Z725 7),(R Z5320 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5956,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u57 Z2946 57),(R (R Z7748 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4319⟩,⟨⟨(R Z966 u84 84),(R Z5400 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),Z6352,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3260 u128 128),(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4947 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5422 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2186,Z6460,Z2186,Z2186⟩,Z3372⟩,⟨⟨Z297,(R Z5072 u84 84),Z297,Z297⟩,⟨(R u57 Z1242 57),(R (R Z5547 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),(R Z6839 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3722⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5219,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1600 u93 93),Z5644,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2693 116),Z7518,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u80 Z798 80),(R Z5343 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1923 u117 117),Z6028,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4973 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5439 u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2240 u99 99),(R Z6554 u28 28),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R Z5091 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5568 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2434,Z6893,Z2434,Z2434⟩,Z3787⟩,⟨⟨Z606,Z5241,Z606,Z606⟩,⟨(R u65 Z1692 65),Z5755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,(R Z7594 u28 28),Z2826,Z2826⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5370 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6130 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z3055 121),Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5005,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5487,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2274,(R Z6640 u99 99),Z2274,Z2274⟩,Z3521⟩,⟨⟨(R u71 Z366 71),(R Z5126 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1439 76),Z5603,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z6995 u28 28),Z2454,Z2454⟩,Z3837⟩,⟨⟨(R u80 Z680 80),Z5300,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨(R Z2874 u117 117),(R Z7705 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4283 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5387 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z2044 40),Z6240,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u126 Z3205 126),Z4670⟩⟩,⟨⟨⟨Z247,Z5041,Z247,Z247⟩,⟨Z1205,(R Z5516 u93 93),Z1205,Z1205⟩,⟨Z2322,(R Z6757 u99 99),Z2322,Z2322⟩,Z3616⟩,⟨⟨(R Z462 u12 12),(R Z5195 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5623,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7274 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5324 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5964,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u121 Z2950 121),(R Z7763 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4344⟩,⟨⟨Z973,(R (R Z5404 u90 90) u117 117),Z973,Z973⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3320,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4930,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5410 u90 90),Z1023,Z1023⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,Z3326⟩,⟨⟨Z271,Z5055,Z271,Z271⟩,⟨Z1222,(R Z5532 u93 93),Z1222,Z1222⟩,⟨Z2345,(R Z6796 u28 28),Z2345,Z2345⟩,Z3663⟩,⟨⟨(R u76 Z481 76),(R Z5201 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1560,Z5629,Z1560,Z1560⟩,⟨Z2596,(R Z7359 u28 28),Z2596,Z2596⟩,Z3915⟩,⟨⟨(R u71 Z749 71),(R (R Z5331 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z5988,Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z7791,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4952 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1081 30),(R (R Z5427 u93 93) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2198,Z6492,Z2198,Z2198⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R (R Z5078 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5552 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R Z6845 u28 28),Z2404,Z2404⟩,Z3756⟩,⟨⟨(R u76 Z580 76),(R Z5226 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,Z5651,Z1606,Z1606⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7532 u99 99),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u80 Z804 80),(R (R Z5348 u90 90) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1955,Z6056,Z1955,Z1955⟩,(R u57 Z3021 57),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4978 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5457,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R Z6576 u99 99),Z2245,Z2245⟩,Z3447⟩,⟨⟨Z334,(R (R Z5106 u84 84) u93 93),Z334,Z334⟩,⟨Z1384,(R Z5578 u93 93),Z1384,Z1384⟩,⟨Z2440,Z6906,Z2440,Z2440⟩,Z3805⟩,⟨⟨Z625,Z5246,Z625,Z625⟩,⟨(R Z1706 u99 99),Z5778,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2842,Z7627,Z2842,Z2842⟩,(R Z4254 u90 90)⟩,⟨⟨Z864,(R Z5375 u90 90),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6184,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121),Z4594⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5017 u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1171 71),(R Z5499 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2284 76),Z6692,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3546⟩,⟨⟨(R u1 Z398 1),(R Z5157 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,Z5610,Z1458,Z1458⟩,⟨(R (R Z2501 u104 104) u128 128),Z7146,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3860⟩,⟨⟨(R Z703 u94 94),(R Z5307 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1761 u100 100),(R Z5834 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u40 Z2888 40),(R Z7738 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4295 u90 90)⟩,⟨⟨Z938,(R (R Z5393 u90 90) u117 117),Z938,Z938⟩,⟨(R u57 Z2086 57),Z6260,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u61 61) u64 64),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4939 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1047,(R (R Z5414 u90 90) u117 117),Z1047,Z1047⟩,⟨Z2163,Z6420,Z2163,Z2163⟩,Z3339⟩,⟨⟨Z290,(R Z5060 u84 84),Z290,Z290⟩,⟨(R Z1229 u84 84),(R Z5537 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2380 126),(R Z6811 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3707⟩,⟨⟨(R Z514 u12 12),(R Z5206 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1578,Z5633,Z1578,Z1578⟩,⟨Z2632,(R Z7494 u99 99),Z2632,Z2632⟩,(R Z4057 u90 90)⟩,⟨⟨(R u80 Z788 80),(R (R Z5335 u90 90) u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1898,Z6000,Z1898,Z1898⟩,⟨(R u121 Z2959 121),Z7814,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4965,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1090 30),Z5432,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2213,Z6512,Z2213,Z2213⟩,Z3390⟩,⟨⟨(R u71 Z321 71),(R (R Z5082 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5558 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z6859,Z2413,Z2413⟩,Z3775⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5230 u93 93),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u80 Z1638 80),Z5723,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩,(R Z4171 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5363 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6076 u99 99),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u57 Z3031 57),Z4432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4984,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2253 36),Z6600,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3501⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R (R Z5582 u93 93) u117 117),Z1390,Z1390⟩,⟨Z2446,Z6955,Z2446,Z2446⟩,Z3826⟩,⟨⟨Z647,Z5275,Z647,Z647⟩,⟨(R u36 Z1724 36),(R Z5785 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2858,(R Z7648 u28 28),Z2858,Z2858⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z879,(R Z5380 u90 90),Z879,Z879⟩,⟨(R u71 Z2019 71),(R Z6196 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4646⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5023,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5507,Z1182,Z1182⟩,⟨Z2306,(R Z6721 u28 28),Z2306,Z2306⟩,Z3572⟩,⟨⟨(R u65 Z424 65),(R Z5182 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5616,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7205 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R Z5314 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5848 u117 117),Z1791,Z1791⟩,⟨(R u57 Z2939 57),(R Z7744 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4308 u90 90)⟩,⟨⟨Z958,(R Z5397 u90 90),Z958,Z958⟩,⟨(R u121 Z2112 121),Z6280,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3257,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4944 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z5418 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2180,Z6448,Z2180,Z2180⟩,Z3353⟩,⟨⟨Z294,(R (R Z5069 u84 84) u117 117),Z294,Z294⟩,⟨(R Z1234 u84 84),(R Z5541 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2388 126),Z6831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3713⟩,⟨⟨(R u76 Z529 76),Z5216,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1589,Z5640,Z1589,Z1589⟩,⟨(R u116 Z2643 116),Z7508,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5339 u90 90) u93 93),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1920 u117 117),Z6014,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2963 121),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4970 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5436,Z1108,Z1108⟩,⟨(R Z2237 u99 99),(R (R Z6542 u28 28) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3417⟩,⟨⟨(R u71 Z326 71),(R (R Z5086 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R Z5563 u93 93),Z1361,Z1361⟩,⟨Z2430,Z6878,Z2430,Z2430⟩,Z3782⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5236,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1659,Z5744,Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5367 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,(R u121 Z3046 121),Z4526⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5480,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z6628,Z2269,Z2269⟩,Z3512⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5117 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u76 Z1426 76),Z5598,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2451,Z6988,Z2451,Z2451⟩,Z3830⟩,⟨⟨Z652,Z5289,Z652,Z652⟩,⟨Z1744,Z5802,Z1744,Z1744⟩,⟨Z2869,(R Z7689 u28 28),Z2869,Z2869⟩,(R Z4275 u90 90)⟩,⟨⟨Z909,(R Z5384 u90 90),Z909,Z909⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6212,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,(R u126 (R u121 Z3151 121) 126),Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5035,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1200,(R Z5513 u93 93),Z1200,Z1200⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6741 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z440,(R Z5191 u84 84),Z440,Z440⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5620,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2548 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3880⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5321 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5958,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u57 Z2947 57),(R (R Z7750 u28 28) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4332⟩,⟨⟨(R Z967 u84 84),(R Z5401 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2121 121),Z6356,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3261 u128 128),(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4948 u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5423 u93 93),Z1076,Z1076⟩,⟨Z2187,(R Z6468 u99 99),Z2187,Z2187⟩,Z3373⟩,⟨⟨Z298,(R (R Z5073 u84 84) u90 90),Z298,Z298⟩,⟨(R u57 Z1248 57),(R Z5548 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2394 126),(R Z6840 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨(R u76 Z575 76),Z5221,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1601 u93 93),Z5645,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2694 116),(R Z7522 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u80 Z800 80),(R Z5344 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4974 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5440,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2241 u99 99),(R Z6556 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R Z5096 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R Z5570 u93 93),Z1368,Z1368⟩,⟨Z2435,(R Z6894 u99 99),Z2435,Z2435⟩,Z3789⟩,⟨⟨Z609,Z5242,Z609,Z609⟩,⟨(R u65 Z1694 65),Z5759,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2827,(R Z7596 u28 28),Z2827,Z2827⟩,Z4231⟩,⟨⟨(R u65 Z853 65),(R Z5371 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6144 u99 99),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z3056 121),Z4555⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z5491,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2275 76),(R Z6644 u99 99),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5140 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5605,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6997 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3840⟩,⟨⟨(R u80 Z682 80),Z5302,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1757,(R Z5828 u117 117),Z1757,Z1757⟩,⟨(R Z2875 u117 117),(R Z7714 u99 99),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4286 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5388 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6244,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z4674⟩⟩,⟨⟨⟨Z267,Z5046,Z267,Z267⟩,⟨Z1206,(R (R Z5517 u93 93) u117 117),Z1206,Z1206⟩,⟨Z2323,Z6760,Z2323,Z2323⟩,Z3620⟩,⟨⟨(R u76 Z467 76),(R Z5197 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5624,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7287,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3884⟩,⟨⟨(R u71 Z742 71),(R Z5326 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5968,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u121 Z2951 121),(R Z7765 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4346⟩,⟨⟨Z976,(R Z5405 u90 90),Z976,Z976⟩,⟨(R u121 Z2128 121),(R Z6376 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321,(R Z4923 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24883 ok24883)
