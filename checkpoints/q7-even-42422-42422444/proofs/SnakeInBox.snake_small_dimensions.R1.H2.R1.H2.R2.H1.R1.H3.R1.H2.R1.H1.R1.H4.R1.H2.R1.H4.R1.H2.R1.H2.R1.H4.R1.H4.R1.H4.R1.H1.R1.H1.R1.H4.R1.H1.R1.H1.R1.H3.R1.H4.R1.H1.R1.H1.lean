import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s36309 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 101164196954120) (lf 90117)) (node (lf 12013887651) (lf 954848888547131420) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 131948912230458) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735727) (lf 137998104789004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268778629) (lf 126450682773515) (lf 675621311187435540) (lf 10268778629)) (node (lf 7449485359) (lf 954862082686664756) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 8855419045659984740416) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 1130511268944838682) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 85772107989020) (lf 7305793443383040573466) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8486511179185817124916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1117024657037197384) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 134702523826218) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 10201415752) (lf 891820490707484740) (lf 711654513434574986)) (node (lf 12953567416) (lf 9150539923744552026166) (lf 12953567416) (lf 12953567416)) (node (lf 15369543845) (lf 9371981937213971415130) (lf 15369543845) (lf 15369543845)) (node (lf 3490133) (lf 1103503968053215306) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597573) (lf 10201653320) (lf 8191327221019652587528) (lf 1597573)) (node (lf 15369412773) (lf 8486367050803601473564) (lf 15369412773) (lf 15369412773)) (node (lf 981896882577490058) (lf 1117018059967332410) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 1130525561656688652) (lf 811091) (lf 811091))) (node (node (lf 10537279629) (lf 1035933474257109003) (lf 101165002260500) (lf 10537279629)) (node (lf 1369155863667154990) (lf 8412580087702768582708) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9003002017000365523092) (lf 9371981922920320254016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678942) (lf 134703328296992) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516339626117) (lf 954862087250280500) (lf 118759604551712) (lf 99516339626117)) (node (lf 106115288703129) (lf 1144013269855191092) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034775) (lf 1144026463994724428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 138001863180336) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230805) (lf 1144030863786229844) (lf 8191327254005001420868) (lf 121506572230805)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1117018059967381604) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 7305541231908302716936) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 1026906486007955484) (lf 8781316788803793485836) (lf 4630585349)) (node (lf 127005875298467) (lf 8412634117704157593628) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 1035933474257174592) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 1130507970007253012) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 1035940071326973963) (lf 8781541973183208931348) (lf 1302673)) (node (lf 1482805) (lf 1144013269854912564) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1008922871206674504) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 1103486373316771876) (lf 3383707) (lf 3383707))) (node (node (lf 100615582834835) (lf 1035927980054724662) (lf 101166210220070) (lf 100615582834835)) (node (lf 532539) (lf 864791188845625398) (lf 532539) (lf 532539)) (node (lf 140202833862815) (lf 8855473099850629562452) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162431) (lf 134703731900490) (lf 3162431) (lf 3162431))) (node (node (lf 6375596055) (lf 1144040759390879846) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 105558888153146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040037) (lf 1103466580228128776) (lf 2040037) (lf 2040037)) (node (lf 3441003) (lf 675614713043927048) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 98963160465415) (lf 7231871351402665394188) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 7084369478396991160372) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174915729) (lf 8265096213702441074752) (lf 16174915729) (lf 16174915729)) (node (lf 7986798679) (lf 1130507970141470742) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 9329000534) (lf 891813891356016662) (lf 1187981)) (node (lf 65424633159703) (lf 9150539922645040398388) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671256) (lf 1035947767908483144) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260687) (lf 134702523793446) (lf 3260687) (lf 3260687))) (node (node (lf 972861642219094152) (lf 918839887301017664) (lf 8191327237512327004198) (lf 972861642219094152)) (node (lf 140200686117047) (lf 1008906378532159542) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 1117018059967332438) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 1103490773510832196) (lf 3408201) (lf 3408201))) (node (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 7114129466) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929895) (lf 1103489669972656136) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424627) (lf 891787497707929608) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155655) (lf 10201653259) (lf 972852292208689160) (lf 155655)) (node (lf 55528894275619) (lf 1026906483658801180) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 119853881704506) (lf 1663051) (lf 1663051)) (node (lf 139654084812974) (lf 1130496974353940492) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 221195) (lf 139647305891898) (lf 7305604288900155785236) (lf 221195)) (node (lf 4228243495) (lf 1026919677798334516) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1008911876761583680) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 1130525562596212762) (lf 2007277) (lf 2007277))) (node (node (lf 10182981046450943836164) (lf 85772108218396) (lf 882795691481792544) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 9371954894725486215220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 9150539935839179931724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211553) (lf 1130512369530224682) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 954875281389813836) (lf 909835988728627270) (lf 981871590588432522)) (node (lf 1581240) (lf 1035927976699150390) (lf 1581240) (lf 1581240)) (node (lf 65428391780391) (lf 9150666044325327929434) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178841) (lf 1103503968992739416) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 123155503964256) (lf 666609712812425228) (lf 1597575)) (node (lf 15369281669) (lf 9371810766343270563868) (lf 15369281669) (lf 15369281669)) (node (lf 182524098199620) (lf 1117019159478976570) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023669) (lf 1130485979774369812) (lf 2023669) (lf 2023669))) (node (node (lf 13758603405) (lf 1144019866924613643) (lf 891813891221798932) (lf 13758603405)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9372062987713613070400) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 134703730999328) (lf 3162371) (lf 3162371))) (node (node (lf 6641530511650192507012) (lf 1026919681288339508) (lf 999906875724562464) (lf 6641530511650192507012)) (node (lf 136901614280857) (lf 100060390441014) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690001951) (lf 116555346788436) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 134704670638128) (lf 3260715) (lf 3260715))) (node (node (lf 120956816408716) (lf 131951596798038) (lf 8781623065464292442182) (lf 120956816408716)) (node (lf 15235375299) (lf 9371972910223507357750) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1144040757645885542) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 5534689829625983565832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 7969669056758351577100) (lf 2483200005)) (node (lf 1368229) (lf 1008892084881113116) (lf 1368229) (lf 1368229)) (node (lf 14832738445) (lf 1144019866924679232) (lf 14832738445) (lf 14832738445)) (node (lf 2040053) (lf 1130534358286712852) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 116557561380948) (lf 7305604289999667413014) (lf 1302663)) (node (lf 1387137825643986964) (lf 8412634130898297126964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 1080980466318344264) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 1103490771363348516) (lf 3260681) (lf 3260681))) (node (node (lf 819742003801809030) (lf 10201137210) (lf 855785095410728998) (lf 819742003801809030)) (node (lf 532509) (lf 8043645207327418089526) (lf 532509) (lf 532509)) (node (lf 139653010940062) (lf 1144030862041235540) (lf 139653010940062) (lf 139653010940062)) (node (lf 3350935) (lf 134705074077790) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 6715425576528734748700) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1035933474257109050) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1103472077786349576) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211631) (lf 828744803935240200) (lf 3211631) (lf 3211631)))) (node (node (node (lf 319495) (lf 1116991672695062580) (lf 882782497342357516) (lf 319495)) (node (lf 11476967565) (lf 819754093999734836) (lf 11476967565) (lf 11476967565)) (node (lf 16107798672) (lf 8855392024062220468288) (lf 16107798672) (lf 16107798672)) (node (lf 16712130791) (lf 1130512368188047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 119853881704455) (lf 7305793441184017317910) (lf 1812111379)) (node (lf 105015777091763) (lf 1035926877187522612) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1026943867054456904) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1103489671985922086) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850651272) (lf 1008911879848591424) (lf 122058139484208) (lf 972878684850651272)) (node (lf 140200551833759) (lf 1080963973643829302) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 131948912394326) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 1103503967650562116) (lf 3195211) (lf 3195211))) (node (node (lf 6644080675) (lf 7084369465202851627036) (lf 6644080675) (lf 6644080675)) (node (lf 98530627489893313900199942) (lf 954875276826345530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574823) (lf 1130514566271811592) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375481) (lf 1071931485487104008) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 123154362793995) (lf 972878683709308936) (lf 286739)) (node (lf 12148056227) (lf 1116978477548388380) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 1026943867054456890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696987758) (lf 1103486371706159116) (lf 24696987758) (lf 24696987758))) (node (node (lf 1269899) (lf 918839882200645639) (lf 828752501322055700) (lf 1269899)) (node (lf 12819226795) (lf 1116991671687921716) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 8486529200181396406336) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 134701314785312) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670547) (lf 85772108382236) (lf 891803990382395424) (lf 117108525670547)) (node (lf 136901614297269) (lf 9150611980239078457396) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 9150593979034708475980) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 1103503965905731626) (lf 3195173) (lf 3195173))) (node (node (lf 2214830107) (lf 112160387448908) (lf 972888582535184458) (lf 2214830107)) (node (lf 5570601027) (lf 1144014369366655030) (lf 5570601027) (lf 5570601027)) (node (lf 13208400238163494748198) (lf 9371972933313251541088) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391835) (lf 5460866824533992112136) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 131951596986480) (lf 666609713886167052) (lf 1335443)) (node (lf 56628540203047) (lf 981870486714122268) (lf 56628540203047) (lf 56628540203047)) (node (lf 182524098150412) (lf 1144046255204073530) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007219) (lf 1103473178103300116) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 123154362794056) (lf 7305793440084505690132) (lf 647185)) (node (lf 3691405347) (lf 98961818452020) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 1026932871938015304) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 134706147213344) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 1116991673835913268) (lf 7305658340891777351716) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 981884780365168694) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418639) (lf 9150566961834990714964) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 134706147213360) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 1144034162321113178) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 1116992771199942710) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175128805) (lf 1144050653250650218) (lf 16175128805) (lf 16175128805)) (node (lf 3457381) (lf 828743704423596040) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 98965106786356) (lf 76969035431948) (lf 10000343173)) (node (lf 12416491657) (lf 9371927859933582409756) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 8412634137495366893632) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1103472078725873686) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1117009264881107028) (lf 972859988789952534) (lf 1187857)) (node (lf 1098979476296319140) (lf 9150503893848021368884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865737) (lf 123151745466440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 1103500666968145956) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 123155503644730) (lf 972878685722574886) (lf 119307280507029)) (node (lf 69823350956091) (lf 864791191127326774) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818520) (lf 1026940568519524438) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260741) (lf 1103489673596534846) (lf 3260741) (lf 3260741))) (node (node (lf 999903581552459926) (lf 7527082315773431414812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 1144019866924613690) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 1103475376321282056) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342703) (lf 7969669054559328321544) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 1035927976698888203) (lf 972878683977744396) (lf 1368199)) (node (lf 15839084708) (lf 8486322028001467220020) (lf 15839084708) (lf 15839084708)) (node (lf 6107603027) (lf 1008911876090413120) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1130534358420930582) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 8781532967083465801750) (lf 10403094675)) (node (lf 101717107859607) (lf 1144013269855027252) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 1035953265466703944) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 1130514568285077542) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 1080969473886650432) (lf 999906875724562480) (lf 50031738740763)) (node (lf 1144019871287591070) (lf 918834386655871030) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007331) (lf 1144046255204073558) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 1130514570432561222) (lf 3391821) (lf 3391821))) (node (node (lf 3422904355) (lf 819740899860201500) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 1008922871206674490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 1130525561388253192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 828753600028393480) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 85772107743239) (lf 7453367386077380771848) (lf 1106053)) (node (lf 1482917) (lf 7822284264148849655836) (lf 1482917) (lf 1482917)) (node (lf 120410282221763) (lf 1144037459110920250) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974511) (lf 1130512367516958732) (lf 1974511) (lf 1974511))) (node (node (lf 9887580933094851559428) (lf 105562176667712) (lf 7231871355800711905300) (lf 9887580933094851559428)) (node (lf 16040583343) (lf 7822284277342989189172) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 9371972915721065496640) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 16844718112) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525703317) (lf 98966247522356) (lf 108856349163552) (lf 117108525703317)) (node (lf 12416639129) (lf 9150620987438333214772) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 1035940071595622476) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 16845832240) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1035944472729141332) (lf 7969885257028256448574) (lf 18143888187405)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 16040911047) (lf 1035953265735155812) (lf 16040911047) (lf 16040911047)) (node (lf 3211615) (lf 6124949611188743929864) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 85771235688476) (lf 7305577262904345001996) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1080949679992668188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 105558888218688) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 137998641790996) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 9329000520) (lf 8781532965983954173972) (lf 647215)) (node (lf 12148170899) (lf 1035926877187407924) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1117004865827602504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 1130496975964553252) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 954863186761908278) (lf 7969849213937586257956) (lf 10256632915856606773254)) (node (lf 34638576115755) (lf 100062672142390) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424395685918) (lf 9150593983432754987092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391797) (lf 134703329247300) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 1035953268822163556) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 9372062982216054931510) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974503) (lf 1103463281693196296) (lf 1974503) (lf 1974503)) (node (lf 3424615) (lf 7969660047360073564168) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 999876089398689804) (lf 11074117765)) (node (lf 101166211170440) (lf 1080949679992946716) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 9150503900445091135552) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1130496975025029142) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 123154362794070) (lf 7305658333195195957270) (lf 2214731785)) (node (lf 1098979476296204436) (lf 8412670159695316156468) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622493337) (lf 136347495612488) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326221) (lf 1130534359360454692) (lf 3326221) (lf 3326221))) (node (node (lf 101715094446217) (lf 131951596798010) (lf 7969876236634862157862) (lf 101715094446217)) (node (lf 69823216705591) (lf 918834384642572342) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 1080987063388209238) (lf 15101321437) (lf 15101321437)) (node (lf 3227975) (lf 1103500668712976446) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293649) (lf 8264952078723155656732) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026937276495052932) (lf 119852807815226) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676941) (lf 134702523547656) (lf 15906676941) (lf 15906676941)) (node (lf 3457393) (lf 747672307484590088) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 9328721978) (lf 8191327223218675843084) (lf 9740205138888510980100)) (node (lf 1433647) (lf 9371765743541136310324) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1080969471202082880) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 1130496975293464602) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 8781623039076013375510) (lf 12013723795)) (node (lf 100617327796375) (lf 8855419039062914973748) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 1144039658134208584) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 1130525563401519142) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 116558433779784) (lf 882809992917844030) (lf 85232590957989897477251082)) (node (lf 4362592305) (lf 8412670160794827784246) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542244) (lf 9150612001129799385178) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375445) (lf 1130525565549002822) (lf 3375445) (lf 3375445))) (node (node (lf 15235063971) (lf 9150404801462079504412) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 119852807929914) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438291535) (lf 1130484879725854732) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 7969741112153366380552) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 882780298319101960) (lf 155653)) (node (lf 15235113123) (lf 85767678803996) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188665412) (lf 139646433148986) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 140203773452463) (lf 1103472078054785036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268844169) (lf 136347495383051) (lf 7231799298206673846292) (lf 10268844169)) (node (lf 3154468903) (lf 98961818337332) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 9371927879724791709760) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 1103490770692259866) (lf 2056411) (lf 2056411))) (node (node (lf 29139004465171) (lf 864776900563173404) (lf 7969885237237047148570) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 1008905279691817012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1144050653250650184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 138001058709546) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 131951596798024) (lf 972885284000301124) (lf 8043492070650799079562)) (node (lf 12953567416) (lf 9371900852629469298742) (lf 12953567416) (lf 12953567416)) (node (lf 9003074083391570215076) (lf 1080983764853407834) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 1130525565817438282) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 116558434197588) (lf 8781623031379431981064) (lf 1138823)) (node (lf 15369281669) (lf 864776897476165660) (lf 15369281669) (lf 15369281669)) (node (lf 119860392116362) (lf 1144039658134208570) (lf 119860392116362) (lf 119860392116362)) (node (lf 811059) (lf 1103512759985618956) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 105560230330375) (lf 882786895388868628) (lf 112710479126669)) (node (lf 1369155862660497424) (lf 8486367063997741006900) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834291348) (lf 1080969471202246720) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678910) (lf 138001863180320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117108525670533) (lf 98966247751732) (lf 122058139484192) (lf 117108525670533)) (node (lf 136902151184565) (lf 9150666023434607001652) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701915) (lf 9372026965513663807564) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 134703462531120) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 123155503644758) (lf 8781623064364780814404) (lf 121506572181645)) (node (lf 14161600707) (lf 1026920777712959542) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 1144039658134257764) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 7453115184498247565320) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 828744804203675660) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 954848888681562140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738501) (lf 105560230395968) (lf 14832738501) (lf 14832738501)) (node (lf 1859763) (lf 1103489670777962516) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 116554004594695) (lf 8191264177221939052564) (lf 1433745)) (node (lf 3557187621) (lf 7822338320538517733428) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603593) (lf 1026937269984591944) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 1130507971080994852) (lf 3178761) (lf 3178761))) (node (node (lf 100615985504407) (lf 100065759543350) (lf 882796790993518630) (lf 100615985504407)) (node (lf 483381) (lf 7527136373262611120182) (lf 483381) (lf 483381)) (node (lf 139653010940122) (lf 9371981933915436531796) (lf 139653010940122) (lf 139653010940122)) (node (lf 3244351) (lf 138002266783818) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 136349643374698) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943859833552900) (lf 981890277923356730) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2040049) (lf 1130488177992351752) (lf 2040049) (lf 2040049)) (node (lf 3457387) (lf 6051207670890045292552) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 98965107064884) (lf 7305658327697637818380) (lf 1105927)) (node (lf 10994736881380318601226) (lf 819754093060210740) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16175079569) (lf 8412670166292385923136) (lf 16175079569) (lf 16175079569)) (node (lf 7986798647) (lf 1103489670912180246) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 131950455947350) (lf 972878684648833046) (lf 1187977)) (node (lf 11437512784544503578662) (lf 9371900851529957670964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006204568) (lf 119853881704520) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293455) (lf 138001058676774) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850667668) (lf 954868684320047168) (lf 107764488110128) (lf 972878684850667668)) (node (lf 140200686117039) (lf 1026920777310076982) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 1144039658134208598) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 1130512371275055172) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 9150395794262824747036) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 131948912115770) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574827) (lf 1103490769484300296) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473779) (lf 909801896485847048) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 155659) (lf 112159246352395) (lf 855785093397463048) (lf 155659)) (node (lf 1315079680977813508) (lf 1035913683047759900) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 58829979623499) (lf 1080983764853276730) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788341934) (lf 134699570036748) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 352267) (lf 105557948628999) (lf 8191048004439824875540) (lf 352267)) (node (lf 7449468967) (lf 1035926877187293236) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 8855446067257749012544) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 1130534358689366042) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190675) (lf 1008892088639291420) (lf 891802890870751264) (lf 99516071190675)) (node (lf 106115288719541) (lf 8486529193584326639668) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 1117004865827684428) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 1130514568553513002) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 112160387285068) (lf 972886383511928902) (lf 1286173)) (node (lf 1597507) (lf 100062672371766) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 9372026973210245202010) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 1103512765085892696) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 125354527219812) (lf 6051198665889813790732) (lf 1204363)) (node (lf 125906229436549) (lf 918820090991411228) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495237412451287052) (lf 1144040757645852730) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 1130488178797658132) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 112159246352456) (lf 972878684514615316) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 9371810779537410097204) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 954875276826345544) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 138002265882656) (lf 3187075) (lf 3187075))) (node (node (lf 7822122132367603810436) (lf 1035926880543096884) (lf 909835981346619424) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 918834384642457654) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701903) (lf 1080980466318360660) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 138003205521456) (lf 3309867) (lf 3309867))) (node (node (lf 990878240020267148) (lf 136349643374678) (lf 8191327257303536304202) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1035927976967716918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 9150666050922397696102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 666607513789169672) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 819754097556504628) (lf 7305604284502109274124) (lf 4630683653)) (node (lf 12416508041) (lf 1026906483659030556) (lf 12416508041) (lf 12416508041)) (node (lf 15906480269) (lf 7822338327135587500096) (lf 15906480269) (lf 15906480269)) (node (lf 2007269) (lf 1130488178931875862) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 1008922873824018516) (lf 101165136347158) (lf 1433735)) (node (lf 101716973740181) (lf 8486421107193269551156) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 1117009263874179144) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 1130512369127571492) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 112160387203130) (lf 882806693175001126) (lf 819742003734659206)) (node (lf 434205) (lf 8265006136212335362102) (lf 434205) (lf 434205)) (node (lf 139652943790238) (lf 9150666041026793046100) (lf 139652943790238) (lf 139652943790238)) (node (lf 3178821) (lf 138003608961118) (lf 3178821) (lf 3178821))) (node (node (lf 12819095703) (lf 810733698726395932) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 105560230330426) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 1130493675550572552) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244399) (lf 7231799291609604079624) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 1116991671687872523) (lf 999876089398820876) (lf 581639)) (node (lf 15906201741) (lf 8043600170231632674868) (lf 15906201741) (lf 15906201741)) (node (lf 16107962512) (lf 9150539929242110165056) (lf 16107962512) (lf 16107962512)) (node (lf 16712130743) (lf 1130514567211335702) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 7453367393773962166294) (lf 1812127763)) (node (lf 101717107957911) (lf 98963160743988) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905995) (lf 123152416637000) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 1130511269750145062) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1026926278358106176) (lf 130854232637488) (lf 1269787)) (node (lf 864796144030826654) (lf 1116992771199664182) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 136347495776342) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 1130525565414785092) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 819740898920677404) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1035940071326974010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897103) (lf 1103500665089097736) (lf 62129856897103) (lf 62129856897103)) (node (lf 3408249) (lf 7453223270889304653832) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 125353386082315) (lf 999900281473581064) (lf 548883)) (node (lf 15369281699) (lf 1144000075715264540) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 123152416636986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713584) (lf 1130507969470382092) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1400971) (lf 918839882200645643) (lf 7305649324896429572116) (lf 1400971)) (node (lf 16040452267) (lf 1144013269854797876) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1026926275271098432) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 137999849668640) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283283) (lf 1080949682677350428) (lf 999890383049900064) (lf 117110136283283)) (node (lf 12953526455) (lf 9371972909123995729972) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1026932872340865100) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1130525563669954602) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 116558433796180) (lf 1071975470918910040) (lf 15944730714125)) (node (lf 5033746499) (lf 981884781439172662) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 1117015860944126048) (lf 16040911075) (lf 16040911075)) (node (lf 3440987) (lf 5534653800828964536328) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 136349643497592) (lf 828743704692031500) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1008892084880998428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980293) (lf 1144050653250650170) (lf 13758980293) (lf 13758980293)) (node (lf 2056439) (lf 1130494775867523092) (lf 2056439) (lf 2056439))) (node (node (lf 253963) (lf 125353386082376) (lf 7453367392674450538516) (lf 253963)) (node (lf 3691405331) (lf 981883680853655604) (lf 3691405331) (lf 3691405331)) (node (lf 65427317907527) (lf 1035940071326974024) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 138004682096672) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957885309060) (lf 1144013271600185396) (lf 972867685371478052) (lf 7822230220957885309060)) (node (lf 9150449853405433594008) (lf 1008906378532044854) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364418591) (lf 8412724220483030745172) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244337) (lf 138004682096688) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 1026943870544150624) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 1144014369366818870) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711999717) (lf 9372063014101892137072) (lf 16711999717) (lf 16711999717)) (node (lf 3506533) (lf 7231790284410349322248) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 98960878764043) (lf 882782497342226444) (lf 11074084997)) (node (lf 1515685) (lf 1008892085552283676) (lf 1515685) (lf 1515685)) (node (lf 6375989323) (lf 8486421113790339317824) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 1130493676490096662) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 7969732112650693017622) (lf 1140957193)) (node (lf 1098979476296319124) (lf 9371864822732938641460) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769417) (lf 125351037157448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 1103503965503078436) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 125354526933050) (lf 999900283486847014) (lf 101715094462601)) (node (lf 35738356211759) (lf 8855301946572114755638) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315872) (lf 1117012562409111638) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342661) (lf 1130511271360757822) (lf 3342661) (lf 3342661))) (node (node (lf 35736342749213) (lf 7822230220953321111580) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276964839618) (lf 112155286896698) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177957) (lf 1130496974085505032) (lf 16175177957) (lf 16175177957)) (node (lf 3375473) (lf 8191029983444245594120) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 105557411708935) (lf 7305793435686459179020) (lf 1630343)) (node (lf 15839084684) (lf 819754095341912116) (lf 15839084684) (lf 15839084684)) (node (lf 6107619411) (lf 1026926274868330560) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 137999044313114) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1035953265466703883) (lf 7969885235038023893014) (lf 12013707411)) (node (lf 135802102669463) (lf 8412697181293080428596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275482) (lf 125351439925320) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 1103500667102363686) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 1116998270905679936) (lf 972886377069330480) (lf 50031738707987)) (node (lf 9371810785588483047582) (lf 8855355989767643299894) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1035953273856082082) (lf 1144050653250650198) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440973) (lf 1103500669249847366) (lf 3440973) (lf 3440973))) (node (node (lf 11208532131) (lf 8264961085922410414108) (lf 11208532131) (lf 11208532131)) (node (lf 13356253318) (lf 116555346772026) (lf 13356253318) (lf 13356253318)) (node (lf 61030076833871) (lf 1103512759717183496) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 7231871349203642138632) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 85772108619804) (lf 8191237149027105013768) (lf 1138821)) (node (lf 1351813) (lf 864776896133988380) (lf 1351813) (lf 1351813)) (node (lf 981896882577490058) (lf 1035953265466703930) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974509) (lf 1103492968776024076) (lf 1974509) (lf 1974509))) (node (node (lf 81000833945388945089052676) (lf 105558888153099) (lf 7305658332095684329492) (lf 81000833945388945089052676)) (node (lf 1071961176664260774) (lf 864790090273521716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 1035933474525855808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388927) (lf 16443179040) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516071190661) (lf 864790094702706740) (lf 122052099309600) (lf 99516071190661)) (node (lf 16711622839) (lf 9371981916323250487348) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 8855473095452583051340) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 134702925594672) (lf 3227943) (lf 3227943))) (node (node (lf 2214830101) (lf 116558433960020) (lf 8191327250706466537534) (lf 2214830101)) (node (lf 13624713411) (lf 1008906379203444790) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 8855473108646722584676) (lf 16040911015) (lf 16040911015)) (node (lf 3277151) (lf 630578717843881992) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 954848891969896476) (lf 7453151215494289850380) (lf 872488965)) (node (lf 12282290339) (lf 1116978477548503068) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871749) (lf 981890277923422272) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056419) (lf 134702523645972) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 954875280248963148) (lf 7453376399873705295892) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 98963160629300) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1144026463994478664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 134701180649508) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 100065759379510) (lf 8191246171619522560036) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1080963973643714614) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 9371954912317672259668) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359031) (lf 138001864130628) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 125354526982244) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692805) (lf 105557948629050) (lf 46734143692805) (lf 46734143692805)) (node (lf 2040039) (lf 1130484879457419272) (lf 2040039) (lf 2040039)) (node (lf 3457383) (lf 8191020976244990836744) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 1026919677798285323) (lf 6125057699778824273932) (lf 13221601413)) (node (lf 1400875) (lf 1144000075715657756) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 9371864829330008408128) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 134700241125398) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 123154631229526) (lf 7969741119849947774998) (lf 3288473609)) (node (lf 1499191) (lf 8486457135990288580660) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 139646433149000) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162383) (lf 1130496976098770982) (lf 3162383) (lf 3162383))) (node (node (lf 119307280490633) (lf 136349643374650) (lf 8191237165519779430438) (lf 119307280490633)) (node (lf 96111964126363120197550110) (lf 954863182198407222) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321433) (lf 1117015860944044118) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 1130522266477199422) (lf 3260743) (lf 3260743))) (node (node (lf 10625612834976808796176) (lf 8412526031313100505116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964839556) (lf 123151745351738) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941733) (lf 138001058430984) (lf 1941733) (lf 1941733)) (node (lf 3482023) (lf 74770012176392) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 9328836666) (lf 675621310113693716) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 864790088797077556) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1116998268757917760) (lf 14698569923) (lf 14698569923)) (node (lf 25233924184) (lf 137999044444186) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161207443) (lf 1117019159478976523) (lf 738675003700281370) (lf 14161207443)) (node (lf 105015642742935) (lf 9150566944242804670516) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 126450951569480) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 1103512761730449446) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 10201251912) (lf 891817192172601406) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 8486457137089800208438) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 9371972930014716657754) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 1103512763877933126) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 864776894657544220) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 125351037157434) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 1130485979237498892) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3416479) (lf 8781397851398063046664) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 891787497708060680) (lf 286725)) (node (lf 8338730055520019054755) (lf 981870486714007580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061188665352) (lf 1026940568519524410) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 139654084813030) (lf 1130493675819008012) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 684626317392527492) (lf 136348770959418) (lf 7969669061156398088212) (lf 684626317392527492)) (node (lf 4228243499) (lf 981883680853540916) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 8412724209487914467392) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056429) (lf 1130512368456482842) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 85772108103708) (lf 90163174998048) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 8855446060660679245876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 954875276960628812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326235) (lf 1130507971483648042) (lf 3326235) (lf 3326235))) (node (node (lf 981871590655615114) (lf 136349643374664) (lf 999906881764573252) (lf 981871590655615114)) (node (lf 12953567416) (lf 981884780365398070) (lf 12953567416) (lf 12953567416)) (node (lf 1892455) (lf 1117012562409242714) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 1103512764146368586) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204359) (lf 10201653334) (lf 5534689831825006821388) (lf 1204359)) (node (lf 12148056197) (lf 8855301932278463594524) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 126450951569466) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1130534357749841932) (lf 679987) (lf 679987))) (node (node (lf 13758505101) (lf 105560230330379) (lf 891794094777827348) (lf 13758505101)) (node (lf 11216124835161333678096) (lf 864790091615698996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106587159) (lf 1144019866924957760) (lf 48934106587159) (lf 48934106587159)) (node (lf 1148555360443547838) (lf 134703462531104) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117110136348821) (lf 981883685014552628) (lf 891820483057057824) (lf 117110136348821)) (node (lf 12416622745) (lf 9372026952319524274228) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001999) (lf 1008922871206690900) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 138001997414448) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 125354526933078) (lf 7969903275824812474438) (lf 86321998758028)) (node (lf 15235342531) (lf 8855464076158700388406) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 9372026978707803340900) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 8190984947447971807240) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 85769020735495) (lf 7231799293808627335180) (lf 2483134469)) (node (lf 12416508069) (lf 8265096193911231774748) (lf 12416508069) (lf 12416508069)) (node (lf 15906480325) (lf 1080969471201968192) (lf 15906480325) (lf 15906480325)) (node (lf 1728691) (lf 1103490770289606676) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 116557292945492) (lf 8191327227616722354196) (lf 1302667)) (node (lf 29140480991253) (lf 918833285802065972) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 1035944469373550664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 1103489671851704356) (lf 3211529) (lf 3211529))) (node (node (lf 711652314142883974) (lf 1116992773347541046) (lf 891803990382477350) (lf 711652314142883974)) (node (lf 483357) (lf 7822284278442500816950) (lf 483357) (lf 483357)) (node (lf 123160269373598) (lf 1080980466318524500) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277119) (lf 134704671424600) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1117024659184746608) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1008911876090232890) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549855972) (lf 134699301470216) (lf 136355549855972) (lf 136355549855972)) (node (lf 3506539) (lf 6124994647185017716744) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 98963160465419) (lf 7453232280287582666764) (lf 73735)) (node (lf 90068884532267569981440010) (lf 7527091336166825705524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107962572) (lf 8486457142587358347328) (lf 16107962572) (lf 16107962572)) (node (lf 7986667575) (lf 1130511268676403222) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 136348502523990) (lf 999900282413105174) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1008905279020646452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007576) (lf 1117012562409111624) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326223) (lf 1103486373450989606) (lf 3326223) (lf 3326223))) (node (node (lf 7969822186296669536392) (lf 105563317518400) (lf 108863999754288) (lf 7969822186296669536392)) (node (lf 140200686117023) (lf 1035927976699035702) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 126450951569494) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 1103492972534120516) (lf 3490121) (lf 3490121))) (node (node (lf 2885984291) (lf 9371756723147742019612) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 136347495497786) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929871) (lf 1130512367248523272) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506547) (lf 972852292208558088) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 116557292929035) (lf 882806691161735176) (lf 286731)) (node (lf 1315106070263537668) (lf 85769020981276) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 58829979639883) (lf 1117012562409111610) (lf 58829979639883) (lf 58829979639883)) (node (lf 139654017630382) (lf 137998104920076) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 614411) (lf 105562176553024) (lf 891794094777696276) (lf 614411)) (node (lf 7449600047) (lf 98963160514612) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 9150593972437638709312) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 134701180551200) (lf 1941725) (lf 1941725))) (node (node (lf 117108257235091) (lf 1026906487148806172) (lf 101166210138144) (lf 117108257235091)) (node (lf 12416639157) (lf 1026919678201331764) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 981896876067078220) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 1103500667370799146) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1008918476918358092) (lf 999907981276201030) (lf 18143888236565)) (node (lf 4765294659) (lf 1080963973643943990) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 9372063002007264231514) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277145) (lf 1103512765488545886) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 126454038847590) (lf 6124985642184786214924) (lf 1335435)) (node (lf 1368103) (lf 954848888547246108) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 131948912394298) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 137998641659924) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 116553870278663) (lf 1071957876316946452) (lf 253969)) (node (lf 3959857203) (lf 918833285130944564) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 981896874993221704) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 134705073340448) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309074) (lf 98966247915572) (lf 972886377069330464) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 954863182198292534) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1117009263874195540) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326251) (lf 134705073340464) (lf 3326251) (lf 3326251))) (node (node (lf 120956816359564) (lf 139648178307158) (lf 120956816359564) (lf 120956816359564)) (node (lf 1613893) (lf 9371981917422762115126) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 9372063008604333998182) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 6124985639985762959368) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 98959939239947) (lf 738667307118886924) (lf 4630814725)) (node (lf 1515687) (lf 1116978477548617756) (lf 1515687) (lf 1515687)) (node (lf 130305886822541) (lf 918839882871832640) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007253) (lf 134700240994326) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 1026937272333533268) (lf 882787994900365334) (lf 1433759)) (node (lf 99517816152213) (lf 918833287144243252) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 1144030862041055304) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 1103492970386636836) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 116558433779770) (lf 891813892429758502) (lf 84122774184073)) (node (lf 1564735) (lf 8412580088802280210486) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 9372026969911710318676) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 134706147819630) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 7084360458003596869660) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 1080969471201902650) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 1103473177297993736) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3285391) (lf 7305586267904576503816) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 1116991672963498036) (lf 882806691430170636) (lf 1122439)) (node (lf 15906152589) (lf 8264961099116549947444) (lf 15906152589) (lf 15906152589)) (node (lf 1728595) (lf 9371900858127027437632) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 1103503964563554326) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570224147) (lf 1035951068658057312) (lf 7969876227838769135638) (lf 5570224147)) (node (lf 105015777091751) (lf 1080962874132316212) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1117015860944044104) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 1103490771497566246) (lf 3277077) (lf 3277077))) (node (node (lf 32437539397651) (lf 1035933477612863552) (lf 972881979022753840) (lf 32437539397651)) (node (lf 1144019871287656622) (lf 1144014369366540342) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789603) (lf 139646433312854) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 1103512763743715396) (lf 3342667) (lf 3342667))) (node (node (lf 3422871587) (lf 7527091322972686172188) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821732469624815622) (lf 112157300195386) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574799) (lf 1130522262853320712) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424633) (lf 7969732104954111623176) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 9060565003) (lf 1071957875511640072) (lf 548899)) (node (lf 12148056227) (lf 864776895194464284) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 1080987063388209210) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 24696987696) (lf 1103489670241091596) (lf 24696987696) (lf 24696987696))) (node (node (lf 1663115) (lf 954868679756480519) (lf 8191093040436098662420) (lf 1663115)) (node (lf 12819226791) (lf 864790089333997620) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 8855464081656258527296) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640414) (lf 138000118136864) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86321931657349) (lf 1116978479696379932) (lf 12348424224) (lf 86321931657349)) (node (lf 106115288719513) (lf 1035926877456089140) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 9150611993433217990732) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 1130534359763107882) (lf 3309861) (lf 3309861))) (node (node (lf 1946378261) (lf 1008922874964869204) (lf 1071978769453793374) (lf 1946378261)) (node (lf 5570617411) (lf 9150566945342316298294) (lf 5570617411) (lf 5570617411)) (node (lf 15504007367) (lf 9150666047623862812768) (lf 15504007367) (lf 15504007367)) (node (lf 3473755) (lf 5682227753418909384712) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 139648178380926) (lf 7010429357724455305228) (lf 1597603)) (node (lf 10847144907794593103878) (lf 1026906483658915868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738507) (lf 918839882200711232) (lf 14832738507) (lf 14832738507)) (node (lf 2023651) (lf 1130496974890811412) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 125353654517832) (lf 7969876226739257507860) (lf 385055)) (node (lf 12282405043) (lf 1008905279020531764) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 112157300195400) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 1103473179177041956) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 864791194214334518) (lf 972878685588357156) (lf 1237015)) (node (lf 4228341787) (lf 1026920777309962294) (lf 4228341787) (lf 4228341787)) (node (lf 105784551419033653416149022) (lf 1008922871877861460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 134702926594110) (lf 3260721) (lf 3260721))) (node (node (lf 4228128799) (lf 123155503726688) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 9150666024534118629430) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1103458883646619656) (lf 1892581) (lf 1892581)) (node (lf 3359079) (lf 7305577260705321746440) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221568645) (lf 98965375221812) (lf 891789696731185164) (lf 13221568645)) (node (lf 1351817) (lf 8855473069064303984668) (lf 1351817) (lf 1351817)) (node (lf 7449731147) (lf 918839884214009920) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 1103473178237517846) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 119855827861590) (lf 828753600967917590) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 954862082821095476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438565960) (lf 126450683002952) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 1130525563267301412) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 126454038577210) (lf 1071957877524906022) (lf 119307280507017)) (node (lf 69823350956087) (lf 9150449851752004452406) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315872) (lf 1144034160575987798) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 1130512370872401982) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293663) (lf 810733700605444124) (lf 53330676293663) (lf 53330676293663)) (node (lf 954875284410613892) (lf 116553870278714) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177933) (lf 134699301601288) (lf 16175177933) (lf 16175177933)) (node (lf 3408241) (lf 693629111553441800) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 105557411708939) (lf 7453376395475658784780) (lf 1122313)) (node (lf 129753781928076) (lf 8855256909476329340980) (lf 129753781928076) (lf 129753781928076)) (node (lf 14698586323) (lf 1035933474257289280) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161176) (lf 1130493676758532122) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 126450951569419) (lf 8191246163922941165590) (lf 14161191059)) (node (lf 105015642841255) (lf 8486484157588052852788) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 1080989262411497544) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 1130522264866586662) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1144019868669952064) (lf 999917870841004080) (lf 85231410240267290920763402)) (node (lf 1144019320927797406) (lf 9150503894947532996662) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 8412724223781565628506) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 1130522267014070342) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 8412535038512355262492) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 1080980466318344250) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324303) (lf 1130534357481406472) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 7305658325498614562824) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 100065759780918) (lf 7969885227341442498568) (lf 1204357)) (node (lf 1876133) (lf 8043645193033766928412) (lf 1876133) (lf 1876133)) (node (lf 112163810721930) (lf 125351439925306) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1103500665357533196) (lf 974947) (lf 974947))) (node (node (lf 9887797105876965343236) (lf 1026926277485690944) (lf 7969741118750436147220) (lf 9887797105876965343236)) (node (lf 62126769446929) (lf 8043645206227906461748) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406036) (lf 8855473088855513284672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310257855) (lf 16845832224) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108257235077) (lf 98966247637044) (lf 107764488110112) (lf 117108257235077)) (node (lf 136901614297241) (lf 1080962874132480052) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832738461) (lf 9371981929517390020684) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 138001460478000) (lf 3260711) (lf 3260711))) (node (node (lf 2214830093) (lf 1080980469002928212) (lf 7969885260326791331908) (lf 2214830093)) (node (lf 14161584323) (lf 8855446061760190873654) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 9371981942711529554020) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 828739306377019400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 85770967367708) (lf 7969660049559096819724) (lf 1409359877)) (node (lf 12282355879) (lf 1144000075715379228) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1008911876090298432) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 138001058529300) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 112159514869836) (lf 7969885233938512265236) (lf 1187979)) (node (lf 12282388627) (lf 1080962874132201524) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 116554004594760) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 137999715532836) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044239291965446) (lf 1008906382290452534) (lf 8191327236412815376420) (lf 10256777044239291965446)) (node (lf 32439015923739) (lf 1116992771199549494) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862875) (lf 9150611997831264501844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522871) (lf 134703463465030) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 1080989265095950436) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 918839882200645690) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081637) (lf 1103464381204840456) (lf 16712081637) (lf 16712081637)) (node (lf 3359083) (lf 8781316786604770230280) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 1026919680415924276) (lf 7305649320498383061004) (lf 11074183301)) (node (lf 32438747488291) (lf 9372026939125384740892) (lf 32438747488291) (lf 32438747488291)) (node (lf 16175079629) (lf 954868679890862144) (lf 16175079629) (lf 16175079629)) (node (lf 8523800663) (lf 137998776008726) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 125353654517846) (lf 882787994900496406) (lf 3288604689)) (node (lf 30239992635415) (lf 954862084163272756) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930329) (lf 1008926169741606984) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 134701314867238) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007061) (lf 139648178307130) (lf 8781532975879558823974) (lf 119309428007061)) (node (lf 96114251527134608856825886) (lf 100061330079798) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305049) (lf 125351439925334) (lf 15101305049) (lf 15101305049)) (node (lf 3293511) (lf 1130525565012131902) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884652048) (lf 8486313007608072929308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 125351037042746) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 1103486371437723656) (lf 1941709) (lf 1941709)) (node (lf 3359091) (lf 101164196823048) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989884648439812) (lf 119855827861562) (lf 6051207677487115059220) (lf 1188989884648439812)) (node (lf 3288719399) (lf 98960878813236) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1144019866924793920) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 138001058578458) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 891797393312579610) (lf 12013756563)) (node (lf 135802505322647) (lf 9371927873127721943092) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 136347495776328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 1130534359494672422) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 123155503644744) (lf 972881985465417790) (lf 120407194837147)) (node (lf 35738356162593) (lf 954863183674900534) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 1035947768177016922) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424597) (lf 1130534361642156102) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 85766739279900) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 126450683002938) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 1130488178260787212) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3359103) (lf 765686706665242632) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 909801896485978120) (lf 548869)) (node (lf 1351717) (lf 1008892084880883740) (lf 1351717) (lf 1351717)) (node (lf 1477229061188648968) (lf 1035947767908483130) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131957436235950) (lf 1130494775330652172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 106507) (lf 139647037456442) (lf 7231817312605183361044) (lf 106507)) (node (lf 7449468971) (lf 1008905279020417076) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 8486511185782886891584) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056413) (lf 1130514567479771162) (lf 2056413) (lf 2056413))) (node (node (lf 10182836931262867980292) (lf 954848893110747164) (lf 855774093314916384) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 9150593965840568942644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 954875278302806092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178785) (lf 1130511270018580522) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 139648178307144) (lf 1071964475802632260) (lf 981870491076804746)) (node (lf 1581246) (lf 1026920777310191670) (lf 1581246) (lf 1581246)) (node (lf 61029808365607) (lf 1144034160576118874) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 1130534361910591562) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335431) (lf 119856969080922) (lf 5682263784414951669772) (lf 1335431)) (node (lf 15369412773) (lf 9150449837458353291292) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1080990361923141690) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 1103464382010146836) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537246853) (lf 1116998269764829248) (lf 882806691967041556) (lf 10537246853)) (node (lf 11216124835161333678096) (lf 8855301945472603127860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775721031) (lf 9372026958916594040896) (lf 52232775721031) (lf 52232775721031)) (node (lf 1148555359906676926) (lf 138001997414432) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117110136283269) (lf 1008905282778824756) (lf 972885277557686304) (lf 117110136283269)) (node (lf 16711622837) (lf 864791188308705334) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1026937269984608340) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 138002265882672) (lf 3244331) (lf 3244331))) (node (node (lf 120956816408724) (lf 10201415766) (lf 8191327255104513048646) (lf 120956816408724)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1117019159479009382) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 8781280757807751200776) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 7305586270103599759372) (lf 4630618117)) (node (lf 11208532105) (lf 8855392004271011168284) (lf 11208532105) (lf 11208532105)) (node (lf 13758931085) (lf 1116998268757803072) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 1130514567077117972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 116554004594699) (lf 7231817313704694988822) (lf 1433739)) (node (lf 3557072917) (lf 8265060178308352278580) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 116555346772040) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 1130511269615927332) (lf 3227913) (lf 3227913))) (node (node (lf 819738705199775878) (lf 105563317338170) (lf 972868784883105830) (lf 819738705199775878)) (node (lf 532533) (lf 864791189785149494) (lf 532533) (lf 532533)) (node (lf 1144037465621479582) (lf 1117009263874359380) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309887) (lf 138003206307928) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 1144050654995529848) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1026926274868150330) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801099) (lf 137997836353544) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162479) (lf 675614714117668872) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 98965375500340) (lf 8191102043237306908684) (lf 188423)) (node (lf 95668988559498) (lf 7822239241346715402292) (lf 95668988559498) (lf 95668988559498)) (node (lf 15034056848) (lf 954868681233039424) (lf 15034056848) (lf 15034056848)) (node (lf 17114800375) (lf 1103490770423824406) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1071957876451164182) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1026919677798563892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554264) (lf 1144034160575987784) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178773) (lf 1130507971215212582) (lf 3178773) (lf 3178773))) (node (node (lf 972878684850667656) (lf 981890282084319296) (lf 118759604551728) (lf 972878684850667656)) (node (lf 140200551833775) (lf 100062672257078) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806307) (lf 1144040757645852758) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 1103500669115629636) (lf 3162443) (lf 3162443))) (node (node (lf 3422855203) (lf 819740897981153308) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 139646433034298) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929839) (lf 1103492968507588616) (lf 62129856929839) (lf 62129856929839)) (node (lf 3252619) (lf 999873890375434248) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 9060401163) (lf 891813890416492552) (lf 548875)) (node (lf 1351843) (lf 1080949679992553500) (lf 1351843) (lf 1351843)) (node (lf 58829979607107) (lf 1144034160575987770) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 134702523580428) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 105557948629003) (lf 999880487445200916) (lf 1155211)) (node (lf 11745452199) (lf 1080962874132086836) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 9371954901322555981888) (lf 119311307530389) (lf 119311307530389)) (node (lf 137455329968348) (lf 137999715434528) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 99516339626131) (lf 1035913686403563548) (lf 882796790993436704) (lf 99516339626131)) (node (lf 101717107974297) (lf 8855464075059188760628) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 9150566957436944203852) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 1130522265135022122) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 1026932875427872844) (lf 1071965575314260038) (lf 18143888236557)) (node (lf 5033730115) (lf 1116992771199778870) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 9150612004428334268512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 1130534363252768862) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 126454038577163) (lf 6272559594774731063308) (lf 1597579)) (node (lf 30239724199971) (lf 85767678918684) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495237412451287052) (lf 139646433312826) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 1103472078591655956) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 9060401224) (lf 7969849205141493235732) (lf 385041)) (node (lf 3959873587) (lf 954862082686779444) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 1008918473160097864) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 138003608223776) (lf 3219847) (lf 3219847))) (node (node (lf 7822230218758660702340) (lf 1080962876816883764) (lf 828753601907441700) (lf 7822230218758660702340)) (node (lf 136902151184537) (lf 100061329965110) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451415) (lf 1144030862041071700) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 138003608223792) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1008926173499752538) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 1080963973644107830) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870067985174806694) (lf 1117024657037197418) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 666607514862911496) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 864790088797028363) (lf 747674506507845644) (lf 9463472261)) (node (lf 1368201) (lf 8855419025868775440412) (lf 1368201) (lf 1368201)) (node (lf 8707854107422429315212) (lf 8265060184905422045248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007221) (lf 137998775877654) (lf 2007221) (lf 2007221))) (node (node (lf 783713206245867654) (lf 1035944469373550603) (lf 891795194289324054) (lf 783713206245867654)) (node (lf 101716973625493) (lf 8855355988668131672116) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 119852807929928) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 1130514568150859812) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 10201251898) (lf 909828290939273254) (lf 101715094462613)) (node (lf 35738356244535) (lf 8486367065097252634678) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 9372062998708729348180) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 138004682702958) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 810733699665920028) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1116998268757737530) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545428901930) (lf 1130494775062216712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3309935) (lf 7453160220494521352200) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 864791188308672523) (lf 891813890684928012) (lf 1237127)) (node (lf 11409850508) (lf 8412535051706494795828) (lf 11409850508) (lf 11409850508)) (node (lf 5839167571) (lf 981890277923536960) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 1130525562327777302) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 1035951066443415563) (lf 8191237156723686408214) (lf 10134659219)) (node (lf 105015777091735) (lf 1116991671688151092) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1144037459110920264) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 1130512369261789222) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 105563317682240) (lf 972885277557686320) (lf 50031738724379)) (node (lf 1144019871287656606) (lf 7822338321638029361206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504007363) (lf 1117024657037197398) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 1130534361507938372) (lf 3375437) (lf 3375437))) (node (node (lf 6644097059) (lf 7822239228152575868956) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 116554004594746) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574767) (lf 1103503963624030216) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 747672308155727880) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523915) (lf 7969849198544423469064) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 7527136358968959959068) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 1117015860944044090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 1103490769752735756) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 954868679756480523) (lf 828753600833699860) (lf 1155085)) (node (lf 16040452263) (lf 7527136372163099492404) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 9150611986836148224064) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640382) (lf 16442064928) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339658901) (lf 1144000077460652060) (lf 107756703318048) (lf 99516339658901)) (node (lf 136902151184567) (lf 8855473082258443518004) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 9371972922318135263308) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 16443179056) (lf 3162407) (lf 3162407))) (node (node (lf 1946378253) (lf 1026937273474383956) (lf 7305793463174249873470) (lf 1946378253)) (node (lf 6644359235) (lf 9371927874227233570870) (lf 6644359235) (lf 6644359235)) (node (lf 16577847527) (lf 9372063005305799114848) (lf 16577847527) (lf 16577847527)) (node (lf 3490139) (lf 630578716770140168) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 810733698323546119) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 85769021095964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906480331) (lf 954868679756546112) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 134700106907668) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 126450682888203) (lf 8191237155624174780436) (lf 647199)) (node (lf 12148170915) (lf 1026919677798449204) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 1080976068271767624) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 1130494776941264932) (lf 3293443) (lf 3293443))) (node (node (lf 47832446984211) (lf 100065759264822) (lf 1071957877390688292) (lf 47832446984211)) (node (lf 3959775259) (lf 1035927976698921014) (lf 3959775259) (lf 3959775259)) (node (lf 105785658228184424664121374) (lf 8855446078252865290324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 138001461477438) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 1117015863091724384) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 9372026953419035902006) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081639) (lf 1130480481410842632) (lf 16712081639) (lf 16712081639)) (node (lf 3408231) (lf 7453151213295266594824) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000375941) (lf 918833285130780683) (lf 909804095509102604) (lf 10000375941)) (node (lf 1515657) (lf 9371981903129110954012) (lf 1515657) (lf 1515657)) (node (lf 6375989319) (lf 8855355995265201438784) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 1130494776001740822) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 119856096297046) (lf 7231871356900223533078) (lf 3288473613)) (node (lf 1098977826827436180) (lf 8265096207105371308084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930389) (lf 7114244168) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 1103512761596231716) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007063) (lf 10201415738) (lf 7969849215037097885734) (lf 119309428007063)) (node (lf 34638576148527) (lf 9371810780636921724982) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556769312) (lf 1026943867054456918) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211591) (lf 1130514569895690302) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 8043591149838238384156) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878448541828) (lf 5771952186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974509) (lf 137997836484616) (lf 1974509) (lf 1974509)) (node (lf 3441009) (lf 7969687068957837836296) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188959098322862084) (lf 9060286522) (lf 7969885229540465754124) (lf 1188959098322862084)) (node (lf 15839035532) (lf 9150404814656219037748) (lf 15839035532) (lf 15839035532)) (node (lf 14295916739) (lf 105560230510656) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 1130494776270176282) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 1080990361923141643) (lf 8781541974282720559126) (lf 10403111059)) (node (lf 105015642841239) (lf 981883681927544884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 1117018059967332424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 1103503965637296166) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 112160387203144) (lf 1071975465952673840) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 954863182332723254) (lf 1581121) (lf 1581121)) (node (lf 195719848542276) (lf 9150593986731289870426) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490125) (lf 1103503967784779846) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 819740901202378780) (lf 12013838499) (lf 12013838499)) (node (lf 15436669062) (lf 1144030862041055290) (lf 15436669062) (lf 15436669062)) (node (lf 69826438324271) (lf 1103463281961631756) (lf 69826438324271) (lf 69826438324271)) (node (lf 3187075) (lf 7453232278088559411208) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 10201686074) (lf 8191246156226359771144) (lf 1335429)) (node (lf 12148056197) (lf 8412580074508629049372) (lf 12148056197) (lf 12148056197)) (node (lf 119860459298954) (lf 1080989262411497530) (lf 119860459298954) (lf 119860459298954)) (node (lf 974931) (lf 1103503963892465676) (lf 974931) (lf 974931))) (node (node (lf 9887797112474035109892) (lf 1035933474257108999) (lf 8781397857995132813332) (lf 9887797112474035109892)) (node (lf 1369129474381430800) (lf 8265006135112823734324) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9002984002601856041108) (lf 9150620994035402981440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773386943) (lf 138001460477984) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136316053) (lf 918833290231250996) (lf 108863999754272) (lf 117110136316053)) (node (lf 12953526453) (lf 1116991671688314932) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1080976068272013388) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 134703328297008) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1117009266021957716) (lf 8191246189211708604484) (lf 86322065875085)) (node (lf 15235326147) (lf 9150593966940080570422) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 1080989262411546724) (lf 15503777959) (lf 15503777959)) (node (lf 3342687) (lf 7231754255613330292744) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 1008892087498440732) (lf 8191020978444014092300) (lf 2483101701)) (node (lf 15503646887) (lf 918820091662532636) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 1026926274868215872) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056371) (lf 1103486372243030036) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 1026932874287022156) (lf 8191246162823429537812) (lf 1187975)) (node (lf 819754100241744018) (lf 1116991671688036404) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1777753) (lf 981901273039798344) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 134702523777060) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 1026920780799967286) (lf 828755801064947750) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 1144014369366425654) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195679) (lf 1035944469642133588) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 138001998348358) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 126454038610022) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 954868679756480570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974501) (lf 1130485978969063432) (lf 1974501) (lf 1974501)) (node (lf 3391851) (lf 5682272789415183171592) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 1035926877187244043) (lf 828753600296828940) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 819754092120686644) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101173905) (lf 8043735284817523802176) (lf 15101173905) (lf 15101173905)) (node (lf 8523800631) (lf 134702523662358) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 126450683002891) (lf 882806692101259286) (lf 9731940489)) (node (lf 34638307581975) (lf 8855392017465150701620) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 1026940568519524424) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 137999849750566) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 105563317403712) (lf 7969885243834116915238) (lf 828746454143238280)) (node (lf 96114251527134608588390430) (lf 981884780365283382) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709958095064) (lf 1080989262411497558) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 1130534361105285182) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516225552) (lf 810733701947621404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47833655337027) (lf 126450682888250) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 1130507969201946632) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 855758700152094728) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188989885118226438) (lf 125351036928011) (lf 6124994653782087483412) (lf 1188989885118226438)) (node (lf 4228259887) (lf 918833285130829876) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 8412697187890150195264) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521802424) (lf 1130507970409906202) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 810733705034629148) (lf 828753601236353050) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8412724202890844700724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 139646433312840) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 138000118186026) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 125354526933064) (lf 1071961177267748926) (lf 120407060603027)) (node (lf 4362477601) (lf 8855392018564662329398) (lf 4362477601) (lf 4362477601)) (node (lf 15906676933) (lf 8855473103149164445786) (lf 15906676933) (lf 15906676933)) (node (lf 3473749) (lf 1103500669518282826) (lf 3473749) (lf 3473749))) (node (node (lf 15235080355) (lf 918820090991296540) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 7114244154) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735783) (lf 134699569905676) (lf 140203907735783) (lf 140203907735783)) (node (lf 3383707) (lf 7453250292487068925960) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p36309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc319830507120db294bc393096a0fc2925c16d25ae4a8476f828b249606bc0e581c71cf60224966524ba526023c9508edf02da4b8494b8eff2532032c96d924b25bd4b6e0f592d7051601a434192d11cf64b9411a85850b163c948fd92db1e4e02ec2e486dd0d5e1da49678f2f09da105c1c583f4a5cb4b4473d92d7051601a438d86b30dbe02ec0de92e3a59e3cba94bc68105224a5a970c089011639ec77f923d052200c413352dfa5ae0a2c966cf1904a6095c96652dd8522099a925c08f1d3206c40d98e7b2496397296dc6830d024b4473d81bd25b3152c79752d78d06115422c92d59e4e47ec79252d3819e00ac0a252d18122492a967c6830d02152a966ce991d7a375c9538e5ca59747ec7bc52a1a5424a4a964c6f302714b1e74291fb1d0d4b1603b800302710a9615280baa587026414f92c18da24afe3fc8730a57b025406752bba56a02ea958d2b101754ae63f386f2a56f1a046538ca30be2327295ac6f325671f9c36f52b18dc2167409c52a184924a82152c6e3054a1cde35c8736a55f001c1f552ad8112022c73c52ab9cf206e472c52a98fee1bba950c685052a023c95052a780ce00fc06c92a580ee491605d92450d854a8e1268f028e031f3438052558d0203049204ec79d8e372c1fe8eca82db1a14949808f02da495414a92a184e24a7e0fd8266a52316141f85255a4aa4a4294ec2db06ee4a72948cf3302da3b6477e81e32526023c34282710522099c018927d1d160224948923901ba3aca948c2912526023c13380272522490c06781cf1f1d48e613e80690d0202ec92486df06ee1acc1b6871b05b608ca0b6d2930d0209a478a8f33011609ec0b681af039e072c7c78e711d66490c03380dd01761b7c359871b24723bf49249253a49e0ddc16d836ca47305b40d7929304d23c540458f3304f6073c7c79243039639c40338eb301ba02ec36d86ab0e5e0a7c340837724720db20b6c68102da48de14a837506e20bb41c4416d9d664a4c799929f1bea036c1348f151dfa07ac034925303164a0c74580592522023c055827b01161a0491b836d06ee0a7c39786ab088e10e435487231ede3e1c12f8041071e05b400b526fa4de1c5a93dc1b90271494e7599253253e37d2929d29304d23c5494c82951dfa07ac799827b01161a0491b836d06ee494a91bd2931e6609a478a81eb04f60b6c93d9236a53f09447a7529d853e47d4119529b8fee1c5a94cc681252f0dd49328370a52b1fe437e52938d0a09cc13b809305224a3a948c685017a030c070827304ee4a3e0fa8266a51b1fdc3aa528b8e0e0772944c0dd25094a1e38b87f70e0d4a160ed80bb248a1c1a941c683250302440c2527f8d561b0c03b527d838e48f2929c0dd24a601a40ed87070e161aac35986db0e2e1b1c05d823500fe01dc2c283e500823df48ee8f6ea4f701a411987170d561b0c06d925324f2000c03b527980d204e493bc23324eb1bd43e6871ca4e704e403b92718dde49be3fb86c2a4db1c24935c7f90dd149a62128410a4cf1ffc3ee526586260e22931c439083d498604a8422a4bf1bdc0f5823324bb1ae438f525b831200cc211525990021efe3fd87bea4af1c7c05d86b90dc5492e341924aa4ab3acc929c1af0d0606c40d98e8b1ce24946048924aa49f07ac119524d8a963e3a91bd2371ce1492e07b8188a4930a7c923c0bb0e5e49163fb86daa4871a0c22b84531efa47ec7c347d981860dd235dc6bb0fb1482e9058696a4830e241b8523f81be0212915c65324561a5a91ec683247702440c451c38ca6470a91cc2ed1e9d48de1778f4e86df194c33b436d86de03341b647838532183239ec5ff0d451afe269920883ff1afc39e41fd83fa07fc32346c18f061b043d08550a46b121c919c7810cf21af635e87f2a463487c915d22b0ff948be32a8674a45b194c34c47398ff61ce2913c64f244d48ae36087e90cf148a633083e70971489e15a82d2a44b194c33c522383ee00da910c55308de1e943be8486a43f197c34c473b8ffe1cea90ec50f0d1d486e324832d0cfd1f863f086268efb1fbc3be52198d02199c35152178ef21e3e3ff878ea42b1e3c3ff87e8a42712e43bc92118ffe1e0a907c031006615ca906c695241718443fe87ff0fa5482633a92078aa248163f687ef0f49480e261920188de12128ffc01d00660f528fec3a1083547ee04a83a1084547e60778128a3ef0a8c8fac7170fee1cba8f9c0c10a891d063fb8740a3e31a04347459d8f9a1bd22cac5950b3a191a0fbc1f703f2191a8f7c07307e547b607a847ea3d703bc09551e98bba1a3a8f3c6490cce19fa8f2c681185d478e333866d0b89106e04a841aa3c3156434751df9bd213b46f851d9812a0e6c8ec51dd80e60e641fa51db80da038c04251d98866106a8ebc5dd0c7a18bc8eac51d0d1d474e20585cea3a319dc2bc91cf8fd61eb63fd87aca39b18f431785dd2397145434751c98c8a18dc0e281c70605471e20584f6a38b194c2d785df238719dc34b91c18fd246fe3ff87fc9ab318dc317831d09ba19fa69bc0ff030534ae6958d37098a3562695c4c9099e34aa8dec6590cf146ee8dd83410692283a8ddca25068a2f328dcc47708f200da8dbc5e50bce02ea8dac1fb051e090a8d9c52108e613c28d8c4c7235946be8d784c9099630f28d7cc3909a631c28d6c3e70805) (ReplayFast.packedGroup 6 0x381677891fb1ddd372e03380bb256a04fa2c3c6830d0212d42a58ef88543161c95092471de205b492582a12532372c76d808b0d0647ec77784591cae0a047b88e928b0f0a84950929904a6161a6e5c0950d064c32355c37106260dd22c3c0690d56491c0b6924b05021a0c12b858723f63b3c6f481e301b600fc6e582a30bc24b9a6e5c0690d671ccc35986c700ed161e12b924702da492c14085871d9e3b2c95584590b16372c76580690d06498c8ec8e051d8e4bd22c3c16d2496491c03482812542078c2c38de90b12036c01f92e7846a49fc38b52ab81b6035c9318db69acb021c212809c8d574a84319924b248e1a04973836d0c7e0a8418286ab02da1a049848d651e163bc4049829104ce0dc40f08eab035e073c0e380dd1f063a1c22d808924713596033868106da0b6c0b682810d0618ec319809523f616bc6b2829108463b6c784803308b2162c93e8c9b11ea08dc955871b0d661b7c3e580bb053a17ea6b2c68323f602543408371039e108c01a82671aca3b6a984c68326154b9e92382a10d064c24973930b9cd6396404a930ca5cf4c2492382a124964a840b686830c7618cc985809523f616bc9738edb261b0a44976c267006a108a973c63f0c664bb418292e726194bb634191fb25da0c4c98682911e12162c4df530d8d0647ec04a868106ea073c211803504ce35967848f130b1612d46b2530b8d023c2c77880930522099c01881e125323aac93e831301ba06cc74383750112073c91c845b1f054c2695082a10d564a6295bc683012a47ec20f84391c311aae0459247054205b4925828125421a0c3558ef11cae3a4c8fd8f7108b23bba355d24b04ae494c04586ab02d9494e06e80db1b8d1aae14086aa8d5f1a0464d92b70bd23292355c1eb00d21a0413087230e4a1aac357872f0e32494c14f52ed8d020cac18c836ca48f4bb434293092526023c98592ed248e05b422a808d24960a44133803103c249f4986923901ba036c12b8dc6a61b06cc0dc8e72a6174bb4923816d08aa0234150924b26163964049829104ce00c40f08e4f24fa037472581b124714c2e342825b2613094c13853078e4a4bde95f82a2a5db4a841509298a48f4a849238ee2a5c300f403b5247a5423a4c0b692a124960a8472b8455011a0a047b8c1b304ae094c6e792a71d6d0a8695092ed05411626778858b1ee10a8695082a10b12161c7784c258ff21b42474d247054516260b692a1184a0a8497b924b25c205b42c58f710b0f498c94944ef85b6493a19ec6831cee3a1c2c591fb1d090a860e592d1184a1614950816d054239dc2c58e8500de0fda150c16d25ee072c612924b25420a8496892ad0b920cf49678ef8867b11542c2806f050206f4276833d07ee3bba19ec68311d20e4c20b87690d5e1b7405d80dd1d250a860b692f703964b449568c252496161c2c481eb00d2172414086850d061a0413087230e4a1aac357872f0e32493c16d836d06ee0a842f48d8723ca09c410e84ef067a081c6d1857924cf189c93387aaa5fb0cdc60452f783964b449568c2502da492c95086831db639e42c58f0923f64b3c97e8f0b1e2606f4276806908aa0a0405d86dd0d5e1da436d86ab0e5e48e415180150bc2105a612c1cb25a205b4925828125421a0c61291fb259e4bdc9768edb1e2639e4785845b011a4bf403481cb259e3c4c34081bd0176492436f83770d660db438d82db046d4bf606e8e94a5db4bf497652f78396309496792d102da492c14092a125c217249828e7725ee3be2982c08b00d207ac966930384c21c6497cc7f90e494bde0b692a12496309497085c908aa096c04582810d0a1a0c0de84ed11d209c4129825525ee02ec36f86b31dc61c6c96652f781b6376a970c08b03964b3c34191fb25a23a1c7788f83037a07ac22d9302a5674acc38d4f0f80d24b32612d2931e1e022c95092e103964b440b6924b0502309473b81eb259a1c64357872504c217249318e86a3ef178c6c04c258d0a3c3c12d82712526022c95092e10c6618ec2d781cb25a205b4925828101c2498c9579305184a3bc40f592cd0e321abc392826104be4c1c97c92f723ed4c1e34186810bc6360412a81711bd2036c91c4c258b920cdc61253058d0a096c13882810c1e09548fb85c9184a17ec3e386ab0e5e0d0415051f79de237a496680db23ed4c0e91c80dd1d554c060d8818f0176026c979c6db0fee1b3a787d2fd25424bb46e98f0903964b443438685252609c410e808f25e601641ff83fd1e1e3c1c070844707b602ac24b81a6a5db4bb494952fd83961a0497e829106e20dd41778388a5ff035c15152fd8d0a09541384a578bc6295a97dc6811856178c61252f98d0635fc613816f14a94bde037868725ee02140a681a6a5ef1a1c027805103554bd601d86b900f608d436180150d561d541f552af88aa11647b846b98e2e1c7c35586b90d861d7495752f3a5424bb4970816d24960a0476d8f091ba6116406d92631e160e4c1f587550eba1aac35c86c30e3e01ec0028234a5e31acc977c6df01754bb60e5868105220dd413482ef04b14bae05d86db0dbe1aac35986c30eb24abe957807aa5d31f9c3ac52e785223c0a972c71f0f3a1d72970c06900d63bba96fc23525b7078413352cd83d608d2931c08f0d06498a925d24b259a375c06c8e98a59b095c78c52998d02)) (q (ReplayFast.packedGroup 6 0x22c7618065050a3a74765c0d901753b1e1be82a683e70d7c0f98f3f0492031403280750d063b3c8fd84231d960e2c1cd84b51d8e0fa275cd3511e06091475c4f3f86be01940e382db03e64a449a88f3f25454a4606680c9018a1a0c7ab91fb08463d5401a838b096a4a441214f3f81160d7c0d78285254e093474e41f3a6a20d7c0b58185038e06bc04681f30b923c1474a828d1e0609149538eb883e70b6c1af806526f607cc2c2929726fa16ac76582451e7d4df676c82451e9d07ce06680c90d02090c30681f31db14dee046935106be071c0d780cd0d024df4306808d26a201942c292970b563d54753937b1e114df67af8eb31e2a4dee14292a686bf21bc0b581850392071c96881af00ca395c7278e611cde4d4406c93651cb2022c14280bb0dbe1f9c3ac835f05b64dec73585c926c239c29bdc0cd01920314032868323f6108c734803507160e6c1218e650b0a4de61fe83ea86bf4b440e48e6f26ca071c730886f1cae4d4472c82851c9e03640d78065011602ec37087cd0e8a4d84738869306be4d9e1be8e5ca6c3033434092db8b3618325cbc0cd018a493c11992db1cb121be96881c7172e39841448e4f01b24d8431f8633045a0c2403283871cba0df44379366972f01d45cb937781b2494c74c4b97a6c206bc5cb9375851249ca9b9c0cd018a493c119936fa5b63a52939c065258a1e7438f82330022001493952c580ca1b2c37b92c4a6db116c92152b3a56608da5cbd36125a2071c31f8633045a0c240e481af018a0194341868126463a7c7ae80d900ee1b0c36386c90fee1f9c3e686ef0e164dbc09c813d172e0394293936ca6e31a0c3408b9706a22cc29b7c70d0dea06bc06280650d0604e409e80e50a424db60c3818b03b94dae349835ea6d31f343a25363835e031403286830272076c0729362a6c34d840e392d100ca1a047278e6101b20a241c3935f06fa4d9c43a835911514d9e9688e4f038e39841be81c91cde4d940d79248a4ff49fc36d53658d06114c22b8e6b23f639a29b0c1c700ca0b7c9918e9f01b201dc36186c50fee1fe436d86ef0da24d8413e8f1ca6c7062c0c35361838e3a7c06c81c91eba06bc032868326c23904073813b096a3d548fd8f57011a114c05d5361838e3a7c06c81c91eba06bc06280650d0649040788e13030e021c0c580bb08a6115c9848f56a6bf3c7416f8e5c8e571e74395535d9d7a3bfc947c093251d4d6e03781cd02891d3e3f3874e8ebf1d243af47038f3a1c0a979d2f301754d6636e80baa6af0364749535581d2039c73b92d11cad4d4e77f833b1e394d4604981faa69f4a640ed534d80ca034c04c80792697492c369534981d604e29a3c33b04bd4d16239852109e54d0e2908d90a683022c12f533f868e4cf61a08a8ca6770d0c1a38bca8e7f1fec39f533580ca03640d981db02724ae438553318e564cb63ce86d683f707ec1478266a6071e7435b46bd8d7a1e0297bd2050aa51e463fd87908fdb1fbc3f6529f8dc602ea3bdce7f25a239822fcc7870f52201a14dc7fb0ef506163419317266217e496893031e3a39840338e9f0366061406681c91eba0a6c7828267253e00d40fa8ee708463b0c13e8f57011a114c996429b81ba1a04045827b05363d7c304860d0c1e1614474930508ae3b9c2d58f548537116c97b4185a5a24c0c7308e9f0366019c78e93310d0e1a0c0c48185006200cc07881ad266a3c1414d93111ebe4bdc22a933988463d5a97bc27b0116037405d86dd1e6e1fe4392824d04c207ac773429b9e3a3c1413d808b01ba1a0414d82971dce4c140f5858504c21814392860f25ed0a6e14d9337849a3cda99ad2d11cc206cc341826704d202a413c82931d86107c7af8f57011a1154996d2a726573cdc12b8ddea653099c7825303a5a24ca498193310c7e18cc342932aa6534cc431f86330d0a4ca4995c309060608f494f932c8bf34c5c73f85f9266a4ca61bb932b2652479299ad3171cfe17e4981c387266517e62fc80cd1cf64c5c73f827f0c7e18cc34082db047a39dc180831326060a4c7458e7306fa329434992cf1d114c0e0348e79255a07ac981924e8bf34cd42fc8e76a66b4cc494f868504e2091473e5333a6562f2a2fcd317045a0e1c2fc53318d0a4cbe049808f04e517e673993171cee01a473d8e7f04fe1a040da837d01ba2f2c4528ca5053e49241ac87330fce1c6c11b93110bf23a2a996c24504e14cae340932b069e0d64652532b8d022ecc1a88b50a6530d5459c473184ca1c9c39287e70ff21c6c398924f259a0d542c282a70c1e1812993c65d0a4e1a62992cf5708aa3d7a968c1c525a14906048868324814c8e0488683007600f47098e41248303c40cf8186a45b0a6415046ab8d5649023fec7ff0ffa48b2374c6e90ff21b12990ce790b923a1a8efd1df1b854c7e2cc860ca63b09ec13e8eda9c0b115c2298e04a6371a040e582ef06e94c66078927c9bfb4c6498d8df9031a37f298dc199031e38aa98cce2d1ce6064c70053158d024c5298bd31305414c561ba831506e14c4e14c93118d024c3e30685b90c111aae34086aa8e471fdc391530d839e033a985c6831e1647ec784523981260a4413381e124714c26341841f256e109497ac03b01354b9e034924f046e162c78452ab8fce1c6a94cc70b24971f9c3635247831a076a7b8c06925c1) (q (ReplayFast.packedGroup 6 0x392c04481af019a019434082831c6639c43068585172f08d438f879d0dc62e5a719c1d11cae0a0c2f98e6f26ca04dc72586831c6639ac730c4ed0b924bf2719c1371c9602240d780c500ca1a0c8fd84231cd20e2c1cd858b1cca0ff41f587590fce1b7c5cbc0bb0e87036472745f383a207340e78e611c9e4d9c0e881cd1cae2d240e78e61051218fc319830900ca1d0c11a8e5d169204dc72580891c9e036473081af00ca0e1c9998ef51ce217cc3574b49819a03140f081eb04ce39623a1c06503a207340e78e61026e392c72b8e4f01b21d0c04482890c7e18cc18481af019a1a0438f87170f3a1fdc371872f26be0e1c15393330c1e46dc3048e708e870a245cb87170fee1cbc14f8e5c83a307443a18e3316913ae675c823696932d240e88e9e8d5f0a2c03280db01761b6c36f87f70fce1cbc38d82a7046a183c2f085850d5d3bd613e80cd0d02183430485850c1e08d475cd1f5054d2d260e88b490e863bd406680c500ca1a0474c80db1d723acc30686090b0a183c15387330fce1c6c11a92cd26dd3cfe1338e949d73177c1504b4983a204dc73981d11d720ddc5a48e9e8fbf1fec3ef862696931d0c0e8868106da0b6c5a48ef584fa3a6275cc74303a238ce09b8e331ce53ade996871e9c670b7c1448b49835e01949a486f50f9a1c749b9474383a23a4a359c6830d024dc41a78355181d0fce34186811692320c1ac8bc286bf14bc5e041d1a62e07421abc065252107460d781d106ae21bc78e81af03a20d5c06c937486af074409b835f01b206bc0328e771dce4d2471986f31c0e1f9c3a186b31db60a1419d835a83a304d409b81d107e639dc773819106ad1ace03282691dbe3adc13f803f0d660a7a363d24b0e650d5e09b8e7706be03640d781db0d8e1c341ab87cd0e6a0a7c76f4e33826e39dc044835f01b206bc0c781db0e1a1f3436a803b01311b1e07580891dea05d21f9c3f3070e3ae21f9c2df07e50d7e340837706be0b6c1b68e3305be3ae41f9c6ef07e604dc73f80eb011204d40e880d9018a019434186811e7e01e436187f70d52005c1c584230a863d5c2a686c69e7f03040628039007601047098f3f1ea51b1e09b8e7f011203640d7806500f21b0c36387f70fce1aa4385801703ba0e3c9648f528ddf033406281e103d64ca21f9c135026e0744341868107e63d4c2008f5b0ab6150a1f9c1371cfe03ac044813503a203640d780c100ca0fcc09d86ef0fee1b3c38392c903ba15342338425088e4bd470952c9818203140c6818f1c82384c02b8f3f888e02aa1f9c0c90d061a042a1855b1eb612ac1f98f549d7304dc34082db06da0b7c73f80eb026a074406c81af01920194341818b1d72077438587e70d8e1bcc79f813b0a86156c7ad84ab08023d547a983f387320fca75cc1370d020b6c1b6813503a21a0c75c4f3f81b201fe032807e9deb1a0c34086fd0ff21c240ee8eb98a9a150a719c3770d020d7c16d836d01b204dc0d780650d0e39dc773808901d60d3c1aa8ee312ba38cc0c581a702ea04640ae86ff0dfa2fdc77a87e70ff21bcc384813b09820772719c1371cee03040628681142606340c78e331c0e015c0ae80ab1dea111c775840117cd0d7e06c8137035e01941af8e7701124d2437786f50fee1f3436186e11d7202ec79f8eb7252300fc03b4f3f81b2019403b803b1c0e3b7c134931c9d73381477c81cf25223b9a437c0d904fa49ca1afc065035e0d7c9a486ef0fee1b0c06c81af019a0194939807704fa0a0c01f935c86bf036409b81af24e607ce13e8e7a826f06bc06680c50d06071c0e4886f06be04dc0f98ee71df23a4c79f8edb04ce00c401a81870846062c778808d1d724a461be8ede9d733b0c9ab81db266a1c349aa87cd1c661b5492080991c0d07ce9a881f325923ae494852c98116021c0468e092577498c7855291a6a204dc1af81c7035e01949488f051d2a03649a680bb0dbe4aec3f3800325914d369a8932384fe3bfa95dd3511d2a03647005291a54604dc1af81c7035e01949488003264604e414292baa54701d49bb529180ea4ddc0e38ed5035e49fe03292a49dab0a1413d8f1c9c03019493f47559c02490471641f3a6a204dc1af81c9038e06bc0328f5d1d5e3c4c06c808b050a07cc05d86db0dbe1fdc3f387070de64d8c1be8f2e83e74d440e48f130116031434192911f0647ec2118f7900660e6c0c38f6b031601041fe9263269a388209bc35f10de07240e381af019a032406280650d060b6c0f98ef91eba3abc9a880d91e263d2c0458285048a3b5401f81e5254e01dc36187f70eaa1aa49488f8323f6108c7bc803507160e6c12180171ed6161409b83fd07d94a46066868108a211547bc8f8f0b5716ac30641f390de071c0d780cd018a019434181f326ae3b9c7498e051e7e3b6c133803508463bc40468edf06fa09fc9244f3f90de3b0c70281c71dce4d5c0d7806501160a149524ec3807600f470392411c6538163418e0483e707cc75cc45b26c2490a0f9c1c700ca07cc3aa87f70d863ae401f8ec31e7e3a7a761ceb9007e07cc3aa87f70d864d440328ec31d2a3cfe06c80769d970a3478a4ec383e61d643f386df035e019403a808b050a4ddc05d4eb983e61d643f386df038e06bc0328f3f048a3ae47618e8f01160a147654f3f83e61d643f386df26a2071c0d78f030492) (ReplayFast.packedGroup 6 0x3c2c14386d11eae0dd416d934701761b7436f87f90fce1c94379871b23ca0972368cf0b0d020cec3498889110e1b44067534986fa3aaa398c02309da3e1c9b681bd01121cc49a3c0db1e4d4c269168f56a3cb0bec9a4930884bb0a1c09b86811de247947ab837505b609728f2cef103d60a1c775c089268d1cc6032809303f6099c7788027006a07841458e650b0a0fd42c4425d80ca493a011c089026e019434180231dd61cc404a91fb26aa108c7bc8f1307363dac02083fd24c63884069825d04f20a5c77c81eb04be01ec925872684bb0254341842300521a0412e86088e633bac011808900ca1a047c1931104f20a5c14c82931e5e3be47ae8f1301b607ac0dd935d081a1cc48f2535d80ca1a049abd2791cc94c8e30292f18c1e23a28fac2a723ea493a93cc58524ab18643024eeba6220a4c14b8279018e13b40de802301121a0c93c91fb083e498c2198423071646dc98d861900ca1a0430285851dd649547774eeb80ca115c9788eeaa637036c0698e0c9dd701943ac871b07d60ff49668eeaa36f13b40de808900ca4adc9858f0701a600ec22b91b6a4f30a4c14b827900ca3c2c778861924ab07ac34086050b0a08d438d87e70e4e097a8dbc3fd25d53d2e1fe8f5a9c6704dc340837505b63c9c2cd827b1de207ac93c41738126099c01381728da31a14070827284bb1a0c04a9363083d05ce342809326ad008e0b7817304ba38cc01180cb05321b447ae40239cde04dc34080231eba0dd41b882db06ee4cd4757402386761b4478980270046099a719c16f02e202240328f4b262209e414c8e3303a2034c01d92f301313d2e276868306764c8c01380230052032c13391b684bb01bc12e86d11eba0a6498d8f4a8da304dc342833b26ba3c4a12ec06f2646097497e8299026e4c6c2769361012a4954067425d80de4c8c276817302de05c404480650d06115c9b293131c663d5c069803b012a107c21184250716026c36986d10fce1fe435886dd002e097405d53619eae0a649b0536580de04dc3418681265a3c2c7828095083e0a64304936388c2033a9b0d31b1e854c8e09b868506764c8c97a935d81260a4c9abc26703ea033c0708276a6ab024c1498267006a1a0c211534d8b0a3992991c33b08ae13b404480650d064cb47858e95256e025420f80d9007610949919300a65b1a04149930ea653167c1fb53219f1e12d47384d558d061a047828e591e263c5425a86931aa94aee9318e209c673d7470984ed1c654ade7898e0909da4aea753cea71dea063c95b46e58dca02ea98bc33b0b92098a984ce6f09da39aa97ec6831eaa3d748fd84ed1ead4bd698584ed1e254bae05d86db0fee1b0c03d52cb884a107a964c06502754b1e0c293211d154abe2e48416a5230d3c0ed4a518d061a0434984ed14a13b2e1428ecaa4af1b6c3fb86c300ca490e02083fd00f546de2118f0a8b571a042d54f5b80ca4baa79fc6810bca17b46524137826e4d44342824904e13bd69578f7d08a23e1a751c6db017538ce9318f569c333b5413f8f049c0f1a0c2298457258d22a606680c503c207ac79f46af8b323c9209bc681019a4c3c09b41d18d06114c22b8f5723f63d5209bc1d1039604dc2f9c5f305160a3477345f39dfa0a247af4137a54607440e585f3026e06bc06680c500ca1abc77e8e8b1ebe3e3c921808901761b6c3fb86c311523c5413381f506ae3b62454c1371d1602240d78065248602ec36e87f90e4a0cec3a1c1eb04bd1abe95181d1039617cc09b86830d5e3be47ae8e890e863c4c19d88a908aa11645cbd2cb1f0522a63a18f1303d604dc7448089035e0314032868301761b7436f87f90fce1c943ac82650b923e0c8fd84231ef20e2c1cd858b26f23daa3a1c1371d1202240d780cd01920314032868304ce00d40f084231f06115473285850b160fd47bc46afa54607440e581af00ca1a0c340845b070e1d0c454808901761b7c3f38759172e1abc7498ee71de23b7c3498e068ddf0df464146af8d5e072c1c380cd018a1a0c34081e103c61bbc133935d0d263a547858e0786fa13b464146af88b606bc032808901761b7c3f3871b03960e1c73282330b160b6c70c86931c0e1abc75584ed0d6538662c280cd019203147aa8f0504ce00d41fc4e078d261abc1be8e070d651abe044845b0d061a0464186af1c0f13b479348a983a2072c1c3845b026e06bc06680c50d0239dc73f8e731cf639e4349837d04ce22a40f086ae8e8707440e5838708b604dc0d7808b0e8639dc73f8e731cf607ac1be86ae972f033406280650d061024211803507160e6c1338f071db62e5c985474388b64a8c0d78065011202ec37087cd0e8a1b7c3f3871b0eb21b6c3fb86cf03a2072c06286830e8647ec20f8423084a0e2c1cd92631c66381c7518e19031e4c22703c0891dd6381c020818f01353a8e0328e618b164b32719c0651d263a9c7518b978b164de23a1c1af0d061d0c5cb8e611ead2e5e349833b06f60d723a1c6830e863a7a5a4c5c918111d0e755833b0b9213b460441d18be6074409b81af019a03140328e4b1cae39bc0448b4926ca38cc72c8267006a1d0c738828b172e03242c2858b07ea39a23a1c1d1026e392c2f98e6f019a395c9b28b49011206bc03286810c1a16143a18e6504fa3972732d257046938ce0e885f31cde4d9472b8b49026e)))) (q (q (ReplayFast.packedGroup 6 0x22403280bb0dba1fe43b480230d02182430280c3257611a400a92689e0f06ec0d88e9e8843108476a80230112019405d86dd0ff21bf43928f071ef23b9a783c6df0fce1c6c03286811b1749e4966442182f2008c04480650d061a0499692eb1e0a06ec05d8d8b0dba0ff43fc8f070dfa1da430c91d925da182421080c31e4b1044790c42508d11d0e0f0935c82f305e4150931302f302240328f1d037605e4799828d01761b8437187cd0f3a1e6c3e787431e4a01cc78e8f33051a06ec01181370e623cbc9a386931dfe14dc0b98c2f8a9a030c235860f0bfa16141fb47439e3a06ec044806502f23ccc14680bb0dba1fe43b48023026e1a0c340874326a23bfc9a4934707fe30bc8db8f2a8e871cc49a641798d02495c78e81bb011201947ad8edf01761b743fc86fd0e4a05e47928f4b1dfe4d4c3a141799e3a06ec0118089265a3bfc9a9934902f605e41ff83fd01ca03a4075818b1e563c8471c8e5d02a2017c24b812aa5ab1a0c96a536186a20a9a9aec08900ca02ec36f87e70e36008c924823305b61aca3dbc58d0fbe1eda3a2c68105263d2c30685850e8947de8fb8d7ca69b0f74319863b0b5e1a0c3408f1d1dbe3ccc79786930b1636029a4c08900ca3b5405d86dd0ff21bf436d87f70d86096c011935302f6000c03c4d8b8112019405d86df0fce1c6c36e87f90dfa1b6c3fb872f0d86008c3408edb1e0a4bf403d858500060014302817b0466183c1a782a69b073cbc25a8e5c9aff1a0c3408d8b1b0617c46bf53479e3a4d1c799531da63a0a0c76f53478d061a0419d8693181d3de619d92b296931a0c7bc8f131f1e47ec19d8b491f0530be01180891f1e3c4c6178f83263f0e4c95752b382f6004412f4f75a56602ea7b1c283249d3a9e3418681026e151c011816b0d0e3bd493191d90ab606a47b18ea71eea1004518531b831e294297ac69325ea36041f38ce6a62f1d5c984c7f90ed1107e04a841ea5fb019405d86db0fee1b0c03d80051cc94bd6349853aa5db06ec011808900260e4c0bd833b08414ad60b686ab8d020a6409b86aa9d7302ec95a813a8d5f04dc032868105320dc41ba86090c1a0ddc16d860f0b0a16643578eb91ddd001e05d86db0dbe1fdc3f386c30eb201e400383e8a5d71a0413c930ea5bf1a0c93045ab852e16aa96dc37d17954b2e3409256a57701949a65257852e4b6a704c0950d06108c1cd8409069a05ac343930b1e0e0ff49318e0903523a541c3818f1dfe0df450a40238e62008a8f2c20b068e0a7a8dbc55b0a8d3dbe16f92729ed73d7c9968f089ebf11442104f5b84fe0a2476f4f4b8d020a4c98f474580ca3bbc784809305264b7a398c6830d0204dc2a54421a65a3c2a12ec2df1b95008e341802304ba10848fd8f790e8a3d6c6178f5d0e623e3c7a5828708b2022403281eb0b163992617cf5b011206ec6174f5b81a64aea617cf8f050e1a0c8fd8f7908b2025403280bb0db61fdc36792630bee38823a2c02304ba3e3c341842123f63de422c809501123c4c0fd8ef90516162c61787451eba06ec7ad4c2f84ba30ba7adcf5f0d0647ec7ad8f789ebf1a0c8fd8f7907fa47647b5442184ba1084617c0db1e5d108612e8f83084230bc7ae4f4ba5423be2617c02305411d16044813700ca1a0404981fb05223be413383750516078416d82330e3e1e7437180bb0e6306c47574421804609747c78455011201940dd828d01761b743fc872508424d4498b8f128843008c12e8f8f08aa02240dd8065051a02ec36e87f90e4a3be42108f130b920cec0f582648843097477c80231f1e115404481bb00ca0a3405d86e10f9a1d1479784210c1e30bc0618469084a0cd4398845501761b743fc87690bc617a420980151cc930be09b817288430a3405d86db0fee1cbc1bc82a684bb1084368825c98331a1413946d184b61a1493182728bef4b2c443442184ba008c9b681bd011204dc340842102da30649a892f51e0a0a541ba83710da20b6c17d83771cb23a5407584b5266a372c0b78bff0bee300a60cc023084205b412e809526da06f40448683183230bc13c829108464bf47738f1d0736162c06d8f4b1ea530be60c825d0d060254976416d82da3d7a60cc0231e2a3b6c145825d012a1a0c211839b236d108612e809500464db40de808900ca1a0c210827908460e6c60c935125ea3c1c77f804107fa036c9754c1984ba108413c8c1924c64c6a60cc0230c661a0c12e91fb0c7616bc04a84230736107c9b681bd0112019434080bb0db61fdc36188890d260cd46178c2b0bc230c422e8c190a42300a444c0651efa490c7b7442184ba008c9b681bd0112019434186d108424d4497a8ecb0176476492b8f068da3025409b80d101a64adc1338027019d1086011834d0be61a0c12e809526da06f4044806501761b6c3fb86cf08424bb4368488780760272368c693004618cc341825d23f618ec2d7868125ea3b6c2c583351855108604a80890d063c54133803503ea108476c8425087200fc04e8e2484bb13b412e930909da1b44785825d04f2008c7c3936d037a0224032833b0d263c9c06d80bb0dc21f343a2873186f20d72368c25d04f2008c2768f8726da06f4044806505223d5c793869301b602ec37087cd0e8a1b449a4835c8da309742768291066a3d5a12ec02309da3e1c9b681bd011204dc03286810e62) (ReplayFast.packedGroup 6 0xfd49a8896725a24a8c3b48ecb0e6214c22c3c37d03b514c64b38683012204dc0c480e525a20f7477a8023030a01942c3808d01761b7c3f386f30b1214c42e49321027514c603285311e2516263a28e708b0f01947858e6b1f06022c25a8eb887eb361c34181370d02152c0b985f307ea024496892a30d0604dc0c480e507ba3bd4032858901761b7c3f386f30b0e05cc2f983f525a216243418091026e062407292a307ba3bd45a48c068b1318cc1ee863b0b5e02347c38e6b1f06162425a88de96930f74319863b0b5e01945a4924911d2162c97d834f1ee9301e793935f1cba360c0468dca87eb0f7477a80231d163a1c73b83f5036a39ca1fac58b011a008c73d80db00ca39940f18e7504a639f20b9d2cb1b0e04dc34186810a96301c0b992d1254638641498f5b00ca0fd476d8ec31df2022c70292a487eb301c0b9809125a204dc95186830312009470c829300663d6c6178e0707ea38240f5808b00ca161495d92cd08a61c7c737879d05be4b1270ccf5b0d0218342cc8eef1b0e381e7b78e68985f3dbc72c41739eb6008c09b86830d023a1c73b854b00463a147a58e7903d6023473d80db00ca1a040b98e891c0e4aec9914c07a596301c9688d8725463d6c9888293185e384e7788e099ede39aa6c3c023026e35f634186811aab152c0b94c2f872611440468f5b0d06024409b818901ca4b4403280bb0db61b7436f87f70ff21f9c36186ad0de61c6c6178d550b0f395c2c3813a9aab1a0c0488137031203c407292d100ca07ac00b803d1c520b7c9274c2f8d06024409b818901e238d47b88eda980f008c74392cb004639ec09b86830d02152c0118e7726220a4c73c81eb08a2023413f80db00ca1a040b9935697f33b5470c8efe8847108c742803303112e5e0328e711e2a3bf40df82df24be1e6a37ac683012204dc0c480e525a2008c0c28065011a11542e48edb1cb20b7c09c86f50f9a1b8405d80d91d292d263418091026e062407292d1004605cc73893211dfa0b7c6e580d91d65259e01192c69113022c6e5487d9cb24cd474a479b80ca39c43a18efc8ed306fc7388e6b0e8b172472c474385be04e2298c4b50275074694686c282e706fc0e18e6f25a23a22011d2a3004605cc150417980ca47d20b9d313004705cc01186830d0205e40e884210a620cec6048c0f0bea0e1c75986d186fa2f0a298c17303a24db4341932502da3d748fd84591d4d07469658173026e1a0c340853103a21aae2a58f5c8a6304dc96785310d06008c0bc833b10fa1aac09b8ef90da22cc41f982df070639bc19581488da30cec01186830c7e18cc180831317860df4757453182f20cec01186830d02303c0b9853117f11aae0bc8173026e1aac96a845325c50fce35983f28d5705cc22886d11e4d05e60b98023026e05e49b684210bee116422a92cf0d551bbe1be83f28d571a0c5cb45f78d0618fc319816d1e2a024c0fd83871d660df41f989670a6f0c641804421a5ae3cca0bcc17302f23c14210930b08a61cc478944219c123d7a0bcd3551e963daa0b9c17305421aac0b9c1790046022403286831e0e05cc9a88e1901761b743fc86fd0e4a1da421086ef0bee14dc0b68f5523f63d5c2e492af002a098229bce190a6d17de37784211e0e0224032817902e64d4470c80bb0dba1fe43b486db0fee1b3c01186830e8605b498f8f57012a498c2fb8e128e871bbc783808900ca05e40b993511c321d12377c17326a23c0c3778f0900e24ca2377c17326a23c142108023026e1bbc359838707e51bbe9a886830d020bc42a58d5488434b2c0b9cf07004602240328683084217cc05d86dd0dbe1fe43f386fd0e4a1da438d888902e61bbc7aa8ee702da47ec7ab92cd255e16141c791dd1ea51bbe01185f30a6f3c1c0448f7882e72224783808900ca10842f98179004604dc34185371eaa3b9c782807323f605cc7ab80c307ee02ec36e87f90ed21614732801508221094474860f08d114de4448f070112019421085f301761b8c3ce87cf0dc21f343cd8023026e1bbc77e8eef1db61cc40398ef902e61a4c61785368ddf2224783808900ca10842f980bb0db61fdc397817900461a0c34086ef0e86301c0658585169235f46c38d7f8bc223a26bec6830be217a49b08c0896930fdc7be46ef911210840bc80230d061a0478a873116921a4c1c386ef1d29301e05d86db0fee1cbc7ba82db0d660a7a3a1c0930e8605e2444cf070112019421085f301761b7c3f3871b0dba1fe439286fd1112301c19d8ee71cc205b2603c02301124aca444c633084218ec1ee85af0be63c1c0bc802301120194341868111123b9c0b6858b1afa36042f188e89113008c21086330c760f742d78f07011201942f980bb0dc21f343cd86830d02222477e873125ea3be2444c023084218cc31d83dd0b5e3c1c04480650be602ec36f87e70e3605e409b8c0702e6030c97886330c760f742d780230d061a04444858b23ee35fa444c02307ba022403280bb0dba1fe43b486db0fee1b0c341888923b23e1c1c98f24980f0f7434186811e2a4b9c2c58c0706b236023a1c74304cd108678380890d02108476a8f2b1dce07ac95d92549e570224032874581761b743fc87250dfa008c7bc44219e0e10843a28f551e963c123a2cf07084205e4044806504fe02ec36f87e70e361d149858edb0c32)) (q (ReplayFast.packedGroup 6 0x3d6c0dd80890d02097c1be80dd266610341af816d1cae019c15285e3066a2f421afc16d1df9097e31f863306123b7c9af837b04bd04de1c3807b004604dc6eb8f3306be3cba1fac38700f63d6c0dd80890d061a041fa8ef11e4e3e1c755806906fa03740b78f830a8e056438687cd0dc21cd405d8f3f1d8d05be7558f8703760224341868126da1a4c05d8c8317a21b6c0b787f70e0e076a1fac07b0d061a041fa854b026d097e19a8b2682db01a492441598a9a077a09bc38700f604dc0ac825f02da3bf41af8ef884bf097c757416d81be0e1c0b681bb011203740348f5b08aa02ec36d87f70e5e1c1c1be81df1d8e1534307846a82db03740348f5b037602247c7936d09da02ec0b686ef0dbe0b6c3f3871b04a208cc0f18ed882b3008c34186811bea371c8ef8df106fa1a4c6414137870e1a1c0d4813708421a1c0d48137070e18fc3198eb31d5e13b4528816d07e637f4184805102b203bc186812888430df4210835f1c42063c19a89fa88431a0c7c78e2509da063c50e4137804637d46e381371be10fd61c380230d061a046eb8f3306be4b6211ac06904690d7e341863f0c661a04276869302da0fcc184815313610cf60118df51ba6371c2e4833b25b501ee996807a84bf13b412b816c83e70df4924407b80f61a04066930e80f701ec0f9408580da02120f9cf0b06763c9c3418681070e3aac1be854b0d062f0c3408bd106be3e0a03dcf5b037602243418681070e01ec76d8edf1d260cec1be80dd10e62f2c5e1840d09da02ec77c86db0a8e1fdc2a6870703bd01ee34186810a9601ea0bcc6e1017501ee03483871eb606ec0448179183207cc19d833d04be13b4757837d01ba2f2c20680bb0dba1fe437e872500f5097e02783870c7e18cc12f433d809e18fc3198f2f09da097e0b683f30612054c8ed41f3809e025c071806d070e18fc3198eff1d2a4adc377816d0612054c042417980461a0c6e98dd71b8e477c19d86d082db18fc319830107060fca09bd31b1b6d02b6979809c80f7097c00881eb02f63bc42768ef88047008c950816c804704dc3418023012a496c03d8023804605b405682a082e71f3437640ad82da04dc341868105320dc41ba837705b6152c3418091026e0624072928303164b440b980ad266a070475740ad9c9e06dc737402382e602b405a816d004604dc03286811cee39ec0bc80930522099c1b8837503c24a720bcc02302e602b405a816d026e1a044b38e7905320dc41ba837705b605e4307860882e705b49508173012a04dc341925b02e601ee0b680231cee39ec13e807b054105ce0b68173026e1a0491b4173a54605b409b86830d0205cc13c837106ea0ddc16d81f301224b449418189031600c40728267263a21f20f9c02303e639da0b9c16d026e1a0c0b98091031200c496e816d05420cf43418173012204dc0c480e52506062c0b692d10d020a64306837106ea0ddc16d887d0d5e11447198e6a867b05b40b9922d0d06024409b818901ca00c4941818b25a205b4032868106e20dd4133837705b621f404580bb0db61b7c3fb87e70e0e1bcc0ed81391c9d05ce0b6834d004639ec7438e7702e6115495a417380463a1c046816d026e019434080bb24721b7c4b38e790fce0a6438d84ef06e905b601181370d0605cc73f8091031200cc99c802302e6061419e8ee726a23c142e492cb02d90cf601181730ef60cf40d98e9e867b05cc78e80231cfe1a0c0488137031203c472092a31ee21b0c3fb86db04fa023403286810176114c3554173804604dc341868102e60cf49a88bf92596355434191fb012a008c09b84230d06025409b83f524b6008c09b80650d061a0473d8e4b255a3a2c06d845901761b7c3f3875925be0e2c1cd8e8107fa0fa425a854b1d110fd6011806525a239ec9568e8b01b6116405d86db0fee1b0c96f839b24863a0219ec683004604dc3408d551eb61a0c0b991fb0812008c19e92d51d0a3bbc06d92d11c0d0cf60b98683012a04dc92d8f5b00f6102401180651d1639ec73b833d08b2036c96f839b1d020ff497e86b9001a08d203dc68323f6008c09b80650d024d5496f8033073648f47408e7b1d0a39dc73c804107fa036c03d86c30fee1c5c6c54173804606140b983f526a2259c968876902e60fd49a889670d06024409b818901e24a8c76580650d0210847238f0b007a022c70080bb26da152c7c1442182e60fd49a889670d06024409b818901e24a8c76580650d02023421080bb08a611549264421804606149a880650db61fdc36184210b924b8471a44218db61fdc361806525c239221fac023026e1a0c3408d5502e60fd42f9853125464b4470981730be60fd429892d10c7e18cc1848023030a1bd412d86b30842115420685f68d6702343418091026e062407292a325a2019405d86db0dbe1fdc3f386c30de61e6c39886b31d8601da359c08d00ca02ec36f87e70e361b6c3fb872f0d9e008c0c282a3249217843598e65046e102c00281e305be027472982691bf51cc60328e5d0e863b7a37ac683012204dc0c480e525a21bd45cb4531804604dc74589671cf63a1c7428e77011a11546be80db0046061403280bb0db61fdc36185311c960b7c6bf8f748a63036c011853101de3dc4715453180e6024c011806506ae01dc73a8039008207d401b83991d010fd60b98023030a) (q (ReplayFast.packedGroup 6 0x1bc2774d7f828a35f601991ee9aab077404d8d37984a1c22641c6eb0da530be0e580ef028930665fc846a980f4a640ee47c3a4961bac95c87c300f11f1e06e819900861f1a5fcc61b0d1d2e5e07081a3089202aa5a4c39923dd294633e84e29363192434749678ec64a2a454c2990c15221e1d7810890fb120c08447f78fee0daa00bc173002d21ce34f837490df146434747ff8c9e192419947fb80a602123fcc69f06e11fde14c86a08fdf09ec98382608fcf1a7c14c83728fcb16041ec47e38e92189a3f0c78f09e11f7607581b10da61b5495c86f30272076c16d87db86ee0daa3e8c0050f9f492c03b47cd87320f623e3c099266209823e1c109098604ea1cfd27100ed0e761cf839d0c8d1ef63a985508f7704bc3dcc51b03511ec606b80450f610c1e1a1810685ff0bfc31c83068f6b4b941f547298e524da41ad47b1810e4b0a056c08701591ebe0348e648f5301a47ba47a781aa4c023cfc05101091ae603586b88f3b06cc953479b84fe3b1a3cbc08d255d1e36046931e8f17114c94b433d83660cf23c3c1b325911e060d9886e8ef7021c443477785064c123bac02323bd01de032807680fb019403e407980ca01e20bac08902e908ce0348232813b021c04e409f810e027a130c08b04c105de044817682f702240bd43ed80d60fb21f5c06b07d5026604380988827023420943e980d60fa21f8c06b07e10fbe03583ee847301a411c423780d208da09fc067027d04ee033813a827b019c09e413980ce04e2208c08d0821105604684148137021c04d42658116099220bc08d082d098e04582628ee31fbc3f0476d8fde1ee23b4c7ef0f5d1d9e3fd87708d631f9c35847658fce1e2a389c7e70e251bae3f386ea8ec71fdc75146a98fee1aa23acc7f70f8d1d563fb87668ea71ea43d3474d8f521e5a3a4c7a90f0d1d1e3d487808e8b1ea43bb47438f521d9239ec7db0f851cc63ed87ba8e4b1f6c3ba471f8fb61d8a38dc7db0f611ad63ff86b48e2f1ffc3de47158ffe1ed2388c7490fa11c363a4879e8e071d243a946fd8f3a1f3a37dc79d0e291bd63e6878c8de71f3438646ad8ff21ab2377c7f90e991bb63fc87108c4f1f9431346e38fc6189a35ac7dd0c4d005e35a80168d631ac400b46ad8d5a005a354c6a9002d108606c806508411b860348f628dbf03ac033927a881f06c420746dd8d021cf236dc0e308d50b5632782d485af193c16b441d812a1072121c0710485099e04982668d4f1a0435346a38d021a8a350c6810d411a9634086a4893b193424e45058d061412283c6830a0d142634185088a071a0c281414b80de052a055c08f0155051603781448b07192c2c144a38c9a128a24fc64d093d126e326849a8943193425042d38c9e0b4a16cc64f05b10b4632782d08cff192433f46d1812234da0c1c091030506060488180830f02440c343f780e60fda35bc3a123dd1ace03891b48d5f008c6f846ab804637b2349c0231bd118360118de48bef008c6e745f58046371a2f9c0231b7d16ae0118dba8b13008c6db45318046377a277c299019d108e2ec868e88434d3c03b440f811203a40c68174881b03bc0a3c06f028d0fe6223846887eb036c7b8414980de05221f9c5dd04e105be13f816e86bf4afc3924335809e01b491f43038b020f5a0fdc07307f107ce3ce8746830b1c0c38f416d8e921db205dc7f70df501ee0b68f4302da3cdc03d816d011a05ac31f863325a20c0c0c2838307e6103405d935117f207cc5fc8f191d3a06fc033835e83e702349688e4f1cba10841be83f4817701ec0b6825f04aa02ea0c4c08701ae011404c416d80f605b40118de904963bc41288ecf03c63d5c7ad92d11cd6019c16f82330e2e1fdc3978f271d5605be06e837d053d05b612b81fa81770e1c968816d0c7e18cc184808d02d606147ad83f3081a103c2058421037e06240b78e991d263a3c16f88a926e61c7c3ce86e30d6e02ec06b875501ce0cd20b7c1bf1eb64b440b6816f2482108a0b7c16f03e6383475e804501590626968816d1eb6108404886830312039407884ef1d263a3c71682df03c60124119801726061c7a277c6830122062407881bf1eb64b440b6842386be05b476f8e391d7a4d7c0f19277067910869688e4f1cba06d41afc0dd03e507ee046816b030a4b4404880230c7e18cc6ef8dd71b7e09fc03381bf070e494c6e3835f06fa07ec1849249081a1bba1fad35100d6228c73485ab0b110d7e04692d10046375c9298dbf1b8e019c0df837d06be36ec07383f5039237c422980bb0db61b7c3fb87e70e0e1bcc0ef813902760b6c29083f287eb008c9688dbf00ce023434186812506062c0ed870d0f9a1b8405d84530a9637c21afc685248209ca19ec0e702710cd60248016854b00cc00e83d884bf008c6ed416d80ce01a472b407b804601ec0b68dc3049639f20b6c16d266e01ea0b6c38700f64d44340816d1e4e3aac785837d06762f445e592cb1f0e178c2f88bcd0b722f220b7c0dd01aa38320b6c07b070e093c9a880231bae4b2c19e407b80f639f401182571b8504de02a91da80f701ec011932a80f701ec7ad81bb011218fc3198681070e0fd409b8ef11e4e3e1c755806906fa03740b78f83039a0c24735933305be2d5c2fa85e3054904de1fa838700f6008c09b81cd02da371c12b8e9c82db18fc319830907e6) (ReplayFast.packedGroup 6 0x1b4a75ed34b013121f6025887c9d73024c14880ce9d4f036c03b46e98802120c03c86e902113a8e07e923a9cef1ab43624e6f80ce3ae2735c061006d39a62b786710c8d393e2ee80a504e50d7e13d829f06be4d026acc27b03ca0982549c1c501ee052a47ec1c705220daa47dc66b062219fa47bc74d100e1e5439e85e30b96187434a48f586b248c2479c51d1da923be1a38a9291cf17a490648cf94020d245df48c18982488245bc5630af1228623784c1090d220638a87aa90e31d4c403485f8a2e157a417c21905a11f16289868e8ee7144c24d413381e20602096c133003a04b227ac5e30d2d0f6e44083db0ee6239c3e284f511dd1f1673788fb09ba20ba27ac7c511fa12fc044808d0a4613d43bec7911d391dce28886831cde23ec3248ebd17f223da3b7c4d71d951c5e197867e8b9f0e840fd43db916e1f1447e8089011a021c38b88ef07b61df446785190a1a230473588e687b70f6c4388e6f11f6173c467849b0ee618dc90d88a08b9f1c5c45b8e6f11f619242e788e70d061a3c2ee85d708c91c5e45b876f07b639bc47d864910be23cc2ed868f0e2e18f424d88ce90bf22dc3b78e6f11f61924046808710be1a3c2ee88c111ea10ae1db842a90bf0f6c45b863d10be126c1dc88ce8edf144c3be88ce87b70f6c3b788cf079623cc1d6885f91ea159472e88438aee1da43e0476f87b6177445b87178efa39bc47d86490b9e239c341868e8b9f02240468e771c9d0f6e46083db075a0234043842f0ede1c5c2e783c91cd223ca2e7c3ad010e02344608871085e1dbc38b805f07ae39bc47d87c511fa023404588f50b9e35623b9c349068e210c092885e87b723041d688b7011a021c3b988ce87a70f4c01083da885710ac7518e5c9d0b0c9c16c4871916e21c4467877d1cde23ec3248089011a3a1472788e70d063a9c3474eab8c86160a753c8b710e2233c04680870bba3b6a742c871119e39de73788fb1cee0ee44798d590f2a1cf43e288fd011a022c7554e779d4e1e4a46fc3310cfd1df674288ef1cee14543c988c10efa0ed446f4e85811202340438e851c9e239c2878edb91820ed43b9c42b0ee63a9e3be88dfa406237a742c08d010e1e543928e8511ce143c46083b508553a163c887a3099a1f1447e85230aa121c63e288fd011202340438ecb11ce21c428c8513118223bc735ce6b09e921c676588e70f8a23f424e8e8511be1d343c8865d0a5e201c3d18edb0d3221c42a888ee90e318dc73788fb0cfe21c44174d598b7a23da438ce6f11f61f1447e8d59065e3a9c4384edb8f8a23f432e86371cde23ec26388ef105e356433f8871065e22841aa86989d97143423a849c9cdf39bc3f58eca9cdf39bc47987bf1cd13b6633985c49d2b0a6c3d685770c421212738c46f05361212737ce711d961fac3c88e9511de39dc76c88c11cde1efc76d8e738c961a3a737c089011a1a0c73988e7079639ba76fc47509413b6676587eb0f7e3b6476dc7c511fa023404585d31d5623da76ccecb0fd61e4474a88ef1cee1d9c3258e71011a021c21783ad1ce61a3a767c22705ad39ce044808d0c7a1a0c2508e729d2b3b2c3f587910ece39c476788cf1d2a3b6446083b5116d3b660468ecb0fd61e440448e710ece3b3c4678e4f11ce143c4408ed5815206b274ac08d1d961fac3c88e710ece3b3c46784cf0f7e0a6c04584850c423a52767c7c511fa022404680871d0a13d4473850d09420eb41e5842b11813b2e3e288fd0ca622dc33c84cb11bd3b1e1e585829ce322047388117105d3b0e327868e9d7b1f1447e808d011623d42f185cf1d671efc757c7d50c213aae47a85cf8bc6173a753c35511413a8e38b876e9d3f0a6c2938e9d8f46154274cd2050cf113d629184f49d0b0224046846d08ea3a1274ac5d111e93a4e3f586788847192c2114e8f8f461e9414d87ed090e187c33c4e8b8ada15ac01b4e89899e121c08081ac9d0f11d42814e8589ee239a740c6011cad39fe30080ce9cfb049416b4e7b8232127273cc4370d1d39de044808d0a16144c7394e7586560e22739c8e71cdf393c467488190860d1444047c59cde1f14340868f0c9e39c642f8343110139be4408089011a021c1a288430a36144428e88cf11ce23047278e6b8f2a1c9421647c58f8a39a42ed88f29cd323d472ec08d0116394a3e2c08d010e1f143a285dd1cb9399618f82d89cc31fb43e04e5d885a230272cc7ed0cf1395e23180ce9ca715942e84e4f88e213da3aec0690eba4ba492e8e4ba5de392600682349c8f023422a87629c83143c2844e3980b602aa71ac19901310d6e13f837d253e07cc1ad4e338a2e06b2716c3eb03a3074403c4e2b87fa0ffc8b74e29809e02aa712c0910a7a033c01281829c43071407b81809c3317742274e1389fe1b4269bc0991a6e0772706c0fd030110861be81b50841382618c814a9c0f06fc16f81389c0b060494080ff0a051fbe0f287ee9c03072c0a24dfd8aba1a3a2d3c4e90a8916862d085a70c8d37ee28c8df58c9a1a3a6f8c51b0d1d37b633786a0874b0e941d186469bd349bc11a4de58ee21e4c2784ddf83c60d5c93782329bb70ad41684dd7a696026a387c70f0415374e954928a9b9f11243474dc781a600ec03b4dc3850e4bba6dfc1cf06d536ee0e784ee9b6f04ac09980f305a1362e077814a9b0f1aec3714d838396))))) (q (q (q (ReplayFast.packedGroup 6 0x48ea3e5c7cb212642e447c531381121e9a85cd2c5262523e699a83ff217223e299bc2891edd23e696d9335258a16e447c83e711c9468e95f91a2a66b424c962933510d3134c26688d11066047c08c88690696211a99ac7cb258a01cc95f91a922e642e4896807300e2457c06d828b00de43cc06580c903661e044198f6f05b60cac1b59198a6673dac347532da17223e2849c7cb0a8e02fc996846b08ce3dac84982072666112413b533380e639145fc5331887240e2849c07321254cb62a383fd2166421a85cd2070cf542ce01480190c9a192c1ec8e42a10f02fc233846b257e464c85c90a301b6421c98f90b2a10f01c484c828b08b201bc84180bf08ce11ac3078f6b0192018c012808d11d21a3c90e81b90a3a060c843531f886a2fe295dc03b25491f2e2a380bf00e61f2c8548e3b08d6119c1fe90a72327110c5fc4e49a58a4c7a3e5d2c5017e01cc038806f00da018c3e5816710662024269918b21c6454489083fd036611ac23380d9230619ec307861908661fa48c99167232246fc22c828b0b160e4c7ab8f6f25764c9c1f847cba58a137c24b806d00e64afc8da80bf08d6183c23380c900e201bc0319189230246148a590df223a11642c58549051603640d986910bfa1f2c38892ab1c921b928c4c42500e601c4037806307fa01048a690e1223e459414580d9036601dc36186c50d96391c612873723120a9c21c81d7013641ba3f2c02900321f92995d2bb001e0fc2994c1090902137a849c25321254c9601d90fd9daa026a641c1991905412e82590fd03264152825c199031a412a991c50f26154c863298694a63f134c26388e4a63b4b14272531b83c64ada98bd2c509bd4c4e0ae84e4a6230e4c208530f8b1617f2985c0c9004a47540c1440f88e212143bc878f09e60634183840ea5c700a400c85bf07b11bf6038806d1ff2018c81192e305161bf2983c50d0d1d151e064806d0d021a0c2a386aea60b4c147cb81931fa94c160cc818d1f294c0e01480190baa15fc1eb4c838136320c08453018baa107297ec27d20014bee73b80789c5b00540028e2ca5eb010403c83c10dde1b12979c5630aed4bc62878ec2a5db0d0c43b52eb8b86238a973c5db23e108c61ab86c304621d8a458c8b10982133445748b19162130c46c52e380e601b4811858b20394b8636382a2904320a441084c710494b76039806f00da40847e984ab203d4b6e05f846aa5b301b47ee413f847249d409f521d8d0602fc2338f6b24394b5e24a868ea5ab02fc233886f1ed702fc7b552d38d324b463de8806a59b175443752cb8a221a3a40ec2df10394b26416882107ce2092963c5db044e3aac16852c5817e4b0e2e1846a9d3b48dc74e47e38cc21f8c91446c188de1b0491452bf817e3dc227dc029086a13ec20d52bb84fa1d7295bc27d0f5d1ae635c8234840b19043228204a56b07140aa8144a5670e341fd83e8a55f078c956c28b0469127e0108029005e00d48dc849ea54f10f41cd841aa54719bc35152a18502035c977529d89fe48ea1d4c3a90c8d4a5e28091fca51703ec0a54133833e04ca941c64f23d14a060d48e3301e248ea93dc3a9083949e632b865924f231e41a08c008f2b1cf43ca5279971a49de1b0831307092436494890d020a265a938c029003211741eb526980de4b4a92fc7eb0f5a15da92dc5ff24af19b43505255893a128c929c47707ad493e335831b0cfd493631182c8a4870ee4920c5650aed48fe1879226a47319bc1b086a4a3ef0edc2bb48f78a4623dc310861f0b96496434a48f78a4623dc8fb5237899a48c61dc8e94a45b1f5430a474588521d143d948438aca210c2e552218572044c16b51f78a4613c28fac5e10ad2172a8efc5dd015209ca8edc4d91d9546de08082d8a36b461c80a83fd231d427e7f8914b07fa45327c7d13f229e17248aa4f878ed21f5a7c1c08f0126176c11382749efb086416c4de99bd201e2101c203071121b605e846a8dbb19b436e484990da04144244f638a1e3d8a7bcc095012214442834f758406031c062837507093dc630c846a9ec702f404a808f005e006c7b183d9089e3dae30d846a9ec702f42de846a9ebf177c3534f5d8c4e3d4e3a384849097174c347481f8a163d4a101c32d0406207c047809304e609bc2ed820710953d6e32c91d090970c7c42586770fd61eb41a188671e5e2172425c6591095207e195881e9eaf115437ec5fd0dfa4a7a7aac35923853d4e04a80910a7a141a7a5c40b09e13d0e2388486910b0254048850d1e85080e10188848f77023c015801b01221eec0d24203863e080a7a1c4750a113cfe34681a88b27164c3234f378e3615da799c68d265d07fe17281ff0ced3cbe2b285788feb086413a41ff83fe1fd2795c03b00f24d2c3bd484b8686212a793c08f0122145c0d44203868621b2100c2010406191a20bc45107260fc498b84169e4b01a40f186a89e3b11541c9858b07e13c660758e6e9e2b023422987629e270a240e192ee9e17035c06e8f969e13046c16c4f07838e0602782c65b0d2d1ff63fe87e89e0711c42794eff8afa22fe8e78676916715942bd48ab916622ac1dc88be91670ef41da88b29dfb39842e646138c263be635d87f083a307441f44ef584fa0a0484f47ef8b921fba778c4ed08213bbe02e812e9dcf17242094edb8e021b5404d4ed58f9e) (ReplayFast.packedGroup 6 0xff41ff8f0f1bea15648d04f0f919a1f2c1678f0ea04707ac3d74f0f87fa0ffc7878fed91da3d9a787c023119702fc46548ab97f221623f3c2831e1d1f2e46682cf00e63fb42a38397115644b406c87cb20464674020807700de01cc879912d03660364038915f0196032405f806300521b0c36486f303ba077c0c5837722e609f43c0837d05b646641b987e70a7a38948d491031c8e063c8d29077210b10e420d5023859e01cc7f68547072e23344558f731177156401188baa04302fc222930308d13fb646684010a8e0e5c16788ab1fda40842ac802300e63d845fc50218b7e49c27f6c8cd0802151c1cb82cf115615647f680731ec202fc234802323d13fb605f84690a8e0e5c16788cd1156156401188ed088a1a3a468c4cb098623427dec0db00e601c48989063007e3b5676a877a9157008c05f8073234e3ddc200919f11d622aa7b7c1bf1edd3eee3fe836e9beb00a400c8499180f14541ea48cd8a8e0e5c16788cd1bea02fc2348fbb180e23b405f8469260647827ddc559180e3eec5fc43e584fa078c056809d07ca1b4c95582349beb0e5c2a382cf119a37d47dd8559180e47a27ddc07300da37ac6f183fb1bc137d62a38397059e2334603844511da4782603c0c9259d23b601480190c9a192c1ec48cd80e601b4810901f07f6406c46688eb80520064221849907a923360368073203e40841fd901b0d5e37bc45dc0bf11572fe4347844508d10b3e2a382cf0ab6157403686af1bde02fc7d7806d0d5e37bc8f44827804a00643278826908f3b0c01280191bea04ba413c64d025d123e33e815d09c50e5645588bb076e2332167c547072e0b3c1fe83950c9a136426b8513091e008c25f855b1066209432b86750fd2484425c8473104e140c258c68f084702fc30d843708d10e561fe8023017e01cc2ad855d231a3ddc0ae88230d1e2fe41dc84690bb220aa167c547072e1f2c2ad80230052006416791290846125c1ec839507a9108e0ae9122872b176499a42cf80e601bc012801901b20e548cf918d21ea125c0ae81b3025e04ac167818b108e44ea1cac0d9097e01c4037855d0846136426b8497104a202441990ef22b60f9c1f18657096219d43f481ed072a09f48b84423804602fc2118f6911972fe434788598bba11a2211c023005200641ec842307a9211e6038356903b156c8c245478a8e1f2c40e88ed107f16e496d481d87ce23623b7c3fd017e01c48ac91a3103a11aa2a3c7cb258a23c405f80730a8e1dbc46584d1262e46741dc883f11d5151e01480190a8e0f6405f883f8b7e11aa2a3c48d088602fc23585470c9a2fe23b7c7cb072e20a408c811f107e0d2c42c448d817e119a1cbc06d00e60e5c7da8e45217e01bc2d580bf091a156c2ac90bd02c2100485888250996130c41988230ede3ef47dd88469f5f2fe4234484780e6422484681a5108e40e2246c7cb072e02fc96288f108d6119c2df85b911d623b424684cb11b1123696288f10caa19d43f887e90e3e484420183ad0772232c28c84a108da48a446c4397872e0ff424690b300da16ac843481d8b1616e4476448d872e0ff41ff848d019201cc038806f00da15642ad90b5213a42140b092c91f5e3b2c24e854b0c6e190432285af0d3e42bc184881c9f7b032405f8025030638cc7ddcbf907f13ebe01480190ed716d41ec448da16601b42d590c5216e157484780d91f6e109422284331f5e430c845845107264c2c2748503082212343b587e524960d5c84a4fb7817e00a400c846907aa0f5c2d884d925913ebe06c8425088e40fc7d6c18f2649211e0c7881a872f01b47dd8847072e4b1441084e51f710e5e036806f1f5221a42ad8fb8872b06cc3d741ed83de07b435a42e18b160a2c97792e907e2004c1cb83951b960b8416e8f578cea3bd635a87e890d312ac412484780da3eac0368fbb00de05842ad806d1f761f2c06492c5102223642a4854509be0f9c23a850d11da1284348806f00da3ea40d980711f5a02fc031846b08ce183c2ff8433088e3ef47db8f91051603547ab47cb819202fc039807100de01b4031854d0f964b1443488471f6a3ea47dd8fb908ce10947d581b309be151428c84e908ea128421984471f6e3e4404684510726104406a92bf02da3ebc77a86e49c9301bc0368fa9036601c47d680731f6a018c95f8faf1f7a3bd406e84590b1639241f8800f002639ba724c75b25d21674977800b0275211e434854d0a8e4b143e5807300da211c8078f6b268e4072434c54d1c91211e9628869108e02fc2358547017e119c7b59338908f4b143e580bf00e201b44238ff108d64afc8499014908f057442387cb00da094c7f6486f8cf620ca423c7cb258a211c43485550f4a1fb4036886f0cf620cc0ae8fdc90df1f2c96288690a8e02fc0368deb08d6119c7b592bf10de408a9a3c15d09ce193496b4847817e11ac2a392c5108e4d1c0ae84e70c9a4d2624a8bf8a68f081c038806d04b1211e05f846b1ed6119c2a3884726734cd4966c64d25994cd60128019025e04ac996c64f23a9211e05f87cb08d64afc96288472047408c26984cd11a1408e038806d20463fe4849c58b0b724cb2423c06f00da059c05f8467258a046428c832b21260eb442384d3217319ec20388a78e861fca423c84703ae229a849c0c900da126c23a854520420fec80d48f98a02)) (q (ReplayFast.packedGroup 6 0x132c261901f1066208c2ac85bd24a90e5e32084a0859f01b4039900f05c2407405f84671ed60b3c26f85191bc64222167c331059d0b8626384cb258a23c2167c07300da208480e84e11bc6183496a41ed817e01cc03682cf072e07b424a84671ed6123c40a82e11f6a01cc036815d0c1a1f2a170c77500de01b41708fa91f5612d4724448f892a02fc23581ed091e0b3c039807100de01b4031801904be37647d8900f1fe23f248068457038212d41c692bf236a40042c583f10ebe209c7ce8b9717f112560f68397059e01cc03684950a7217dc7f0806d1fb619f43ba855d102a1a3c13e806d00de3f04747877508ae018c41f85ab08463c2c2c28fe30eba1e2a413c08704fa035c37245f78a7207b496c4539892a15340f6848f072e0b3c039806d036e209c12f8dd9201e403422b838d0aba14e42fb88591f3917de0368063010e035497e86e48a7301b4039900f00de3f2425a845701961d7c38683f10a7216142c586910bee4052413c1ed072e20542ae882700e601b430688ca908f211c34748ab9f42216641f868e908f02fc42c483f817e112c7d74827872e0b3c0f6855d104e1dd440a80bf11550a0e13e82828ba702fc23485d30729209e1678775072e07b440a868e8eeb147c064806f00da00a401286830be64b7c91e84b50eea235240ac06d004a0064327864d1b72057409748119df21842141c2831ff917de30c860a8b5702fc34286890d1a2fe423485d90b890f9605f806f00da018c2f98dbd1f963e4c02380d50aba2fe42348253084a3f0c1f28fc6892b07b41cb855d00da01c46e685f7119507b61cb80bf00e601c401181ed0b56453484d8eed02ba19f424a868f17f211a4129842508963ef48a245ab83da008c1cb8073102a16ac2ae88111e7a1a3a408c55d004601cc4088e450d1d2046011815d108d16ae0f68023072e16ac4088073211a0b860ae82e0902307b4039911e8b5702fc235860f08ce20542d5804103da0e5c167807300c603640db8827257e01dc8c791890d86116c14588110ec5209e0db80d9017e119c0398063104e236495f90c108b601dc3618f150ec642ec0439330904f02fc233802302ba209c3e5482d85be1e0224ac02500321254095851709cd205e3618076902b02fc409c61b10b1203e40b88130cf61fac3df8e5d10291f2e96b93348b57123c0f68073072e4604858815d097e100c33e85478e3e20cc3f8867a895b09f43d342e1817e12b423541ed8a8e0ff41678457091e0e5c039807100da018c0f681c1096a16ac8a582e1257e46d48b1858b01b64cac84942e180e2452c25a81c108ae12fc031845d104a447426e80d911c6203c84a88e505c2184c33d45ab859e0e5c24783fd0a8e07b403885ab02ba426484a90a28b570b3c1cb848f07fa151c0f684b3896a2092256c8270cfa4d2427341ed88ae12fc038806f21be420c86b867d02ba202441985ab106219ec3f887e9219a1aec06c81b72592161441284b3095a07b495b86148b570574037807121ae117430c90f10b1620fc4164547872e0ff42a387cb0b5619f42718495104e008c458c0bf1f5d1f2e1cb83fd0a8e05742d5c3fd091e0b3c038806f21be452c84a91628a8f008c05f90b3210e11a4249c55d17f1123e00c8029091e0f5c2bf839700da0f5424b85ab09261f2a247c547072e22c424b848e9d1f01bc03681b703823f02458c2cf11620e5c2a38e8f096a0eb425f867d1f72101c38f87f10cf623927dcc547059e22c474784b50382115c7d9844700e2018c8169031086640ec04690929f6710947d6c0d300763b52747c42500de111c812907b036e4204037806d1f52034c01d807120fe018c1f2825320f923ae0f1823291b301c4039909b04fa4292462c5e90b1922c61cb88c50aba01cc036860d116123464538402918b01b4039860d017e119c22188b08a8f23b42a3902100da097c34748b1a0421f2e476868e8a8f0e5c01480190926110c1ea4397817e00a400c83970a8e1f2c458844307aa144c23348b180e601b441e900f0802460241ec3ff07f640323e5c547072e01cc03690ab2022462c47583fd2305151e1cb8029004a00642a385150a2e144c1ea883d0f9604c4192812a9133195c33c483d804a006441e813102560ca446888c509a2239241ec07300da20f47da8401216120f61ff83fb1f65151e1cb80bf00de01b423384430a8e1f2c0b088208f9701cc0368fb9217a0ff485a4547872e1a1c34680bf08ce1a2c90e930b0892147428c8443084a0b3c037806d004a006499a813106520c843e58547107a12d47e883fd21d920f646c88c5107a239444c8e8f03ae155a3e5c8b111a223122a3c07300da40748969077220603647d643978f960b3c1cb8f0f004602fc039846b0a8e42747b98bf8a13b151c05f846b00460ff47f68bf8a12b115c03181c1096a203c849c0db04fa1d8c73786c3000601da2a3c821119a131c265833111e10e5e3e58073059e0e5c2a3918a872f01cc167806f00da0ffc1cb47cb859e424c84a87cb094e23323e5c07300de01b43e5509580da37ac3559332a1273c3c167508f80e6422e03690898c1a1a3a787c51f0abd37d677c836e919b02fc23588d90c1e134c97588e48f973f347f084a90a9e23621cbd0e109520e5a2a3c06f00da0ffc87184b5072f059c41242cf872e151c16788cd0f96) (q (ReplayFast.packedGroup 6 0x13ac32a87de8dfb06cc06c803d0dfa1e1c3ac440f9046320c22883930da61b3c37592b901761d54471840f08211e1e05f88ed08d6008c5fc476f810e02348324759817e119c212807100c6418495f8087104645748a186cf08b20a043b146fd817e11ac233802300e2111c7748bf88bfb13a420845558366036407383f504fa1b0c92592a925361e1c1f383e31c950f8606c803d00ee066406c803d1d7902d604381e3016a0d5c1ef8e76816b078c04380d306ae1b0c954929b1e4a04ec1f080b5046912ce0f6810100de01b40b0882503da1bf4167806d020201bc0b0880907fa0ffc038806307c612cc8ac91271c5603640d987ce89670b3c2aa81ed01ce1bf4036810100de058425985fd07fe0ff47f688ba8bfb0b3c1ff83fd1fda008c0f681012342235440e82cf03da00f41ff82a300e2458483c91ab22ea021c1c983f50d863c94129913c8aab15540f6810100de01b496281611065155616786fd07fe0ff47f68023017e119c235855523261dba2aac0bf08d6183c0f686fd059e0ff41ff80e700e21554715915923460fd413e84590b161b0c954875911c6381c7dd85fc8aab0b3c37e83ff0cf61fcc3a980bf08ce109423583fd1fda07b40118101019201c4031881d25c63b2c2a2881507be12d41f1916120f208bc2aa4815902a07b237ec1ed0dfa0b3c2558815820201bc03688148dfb07b4167810100de01b40b086fd07c6209237ec06d03da0404037816110123f940388ff9059e20f416d82df202e06cc038806d1ff2039c06480bf00c6402413e80dd02f239bc37984b525ba21a423592bf0a92183c34886fc90d3032c06480bf00da15340ef81dd06ee062c0c683731c4a3f5a41ec809036601b40738063107a4ac406e9008907b01c40368ff904fa4022358c4d910490a8e03682a3059e1ac441e901103da01bc080815f10d24c72358c06d0546376412f80bf11b2110c4348c18845f010c04380e70366208c06a86d30d9e4ae43588763045e04e246cc0bf08ce21a6036806f05463f2416781ed0202057c4348825202212d42ad9012903b408405f844708ce124e249868e85470a8c06c80db22290a8e0f6803d00ee0a8c36192a90d8a07b401e82cf07fe0404038806f00da018c0af880911b24484871915111aa0cf40d980e7232211441c9881d0d59236603681ed020201bc0af88ed0d8a3094167803d07fe02fc81088f108ce20a42128447172e236428f92c5240e21ba5cbd0cb1046410a478c06d04be37f246cc06d03da0404037815f10121b0c95482cf01ce236489188e3838212d409d48d983da039c36192a90d8a00f4167807100c61e1c19e81b307be12d41f186ad22a62076117876285471b0c95482cf07fa0ffc0f6806f2306437c07382a3103a447425a878685470b3c1fe86cb0e6e02fc039806d08d64afc30791b522c60a0415148d580520064455c43323b2210676583d49077070409c480f84fa036c7b745ab8772130c8ce42cf80e616ac1679118875f06fc99b42cf83da0b3c2d58073223e0ebc038911107ea1b2c39b827d01b60d2414f43af80e601bc86780e700e244441fa86c30d8a49ac61280db007a0424240880f224a0ed41d7809b20aa094c8858f25011a202c21c912a901f01cc014801907aa1094223809b20a9074e0e9829e8f9f0fd413e92448b571f3c0d9806f00e606dc87a81b12192399c0f6806d0c1a040440791e10ab615642d58161107e06b440d480f80de01cc733806d0c1a02fc2338f6b08d61f769918bf88f9f0b3c0f680d9007a032405f8073004a1f3c2338f6b08d6109440788ab11aa423c28c851d0a1e110c0c1904b10761f741dc85bf10811f7606580c900e601bc83990e92202208c07387dd0da6465c95c8e0691ab0404039806f0c961a2c4768e671ec2385c0d680e70332320c1dc8840915702fc7b5846700e6111c224908f0c9a19247b0840109be3dca407c0bf08d6119c167807300da18340f680711dda203c831885988922fe2407c06f00e601c486c80e7017e119c21280d9007a06644118c830da612043e1931722bd1f3e16781ed01b200f43e7880e9043157442c47cf8f9e1c2a407c54d059e03640ee85ab8192062c012807303da0b3c410904b0306142c0cc806f208e039c038906320de036401e88ab204241cc20090770cfa16ac21182530b6a41d403b905d101e0e3c79286c2915701cc70b908a904306340c5807300da183406480bf004a00640558515088e20840c188ab1ec22162455c0bf003202ac21c851500e601b43068401115618bc7b9855b0a0522ae05f80190156145442c482180e601b43068e8310b10b3e039806d0c1a07b40378de31f9a039c1678821203a3f840d9813b25721c2c46a855d11b2035445548d98aba1534036807300de3f340d98de30c1a07740cc88aa91ab01b4039806f1f9a07b41678fe10366039c09d86f70e6e01b40398fe1017e11ac307807100e601b47fa900504fa037415148238332208a465c51d17f1211e04581eb0d59209e021882381aa026a410c06d00de12fc080881582c220923e5c043032604222fbc6eb0dfd124e01480190a26301a247c1991aa90b3e167848f092514e6021849581aa320a249c06d00e602fc23485151bc61834423448f83da01b403982cf1bc61834080849308ba01b4039806f1f9a006480e81610952) (ReplayFast.packedGroup 6 0x17cc05f81e8873f006416781ed073e0ff41ef803d0aba156c2a6806f00da17cc05f868f1042408486690ef208a03640db861b1e42123a1efc06f11da398a1cfc06f00da00642f982a3059e36f46fe855b00de01b47e98e8f1f8201c47e28dbd0aba17cc810883f07c90e562f9868e816b14642504019816a12cc98e80b509660a8c00c867d1065006605a8019096612fc16781ed020201cc0388673104a4b2427184b5096e144c25086750c6e19043f887e90b5e1aec8df85df0d2a20d42ff8611106109a62ec864b005314548f84019816a12cc25f82a3075a19f441990b909660a8c33e80b509ca006406c81ed007a12cc151867d016a20cc40483ad097e039c167806300521ac496483df096e19d43f587ad00ee16d4361882b0d52159c2bb402989660a8c33e80b509c500660148019081e1dac25982a30cfa02d41d684bf04d2151c2034269896607b416782a304d201c427583950d62156c7db84b5084a444c88d905901b60e7a1cac2a3096602d433e84bf072a4814437440f816a4b2416743e388e212121cac4bf0aae20a2134c06d0be908be319868e83cf010c24740b5896607b415182cf016a09a41ca84fb07c600a400c83d909b208bc20783d7084a039c064806d00c613ac7d18f97011a11441c981b31f36037413e86fd03ce12d49848fa50b4e1042207c07100da13ac7cc422f803200a41eb842507b21204073807100da010c11784951fb108be0218097003200a41eb8425019202fc0368063045e3f8c23584510c1e103c7ed8f0b084607040dc81bf1fce3f547ef85490ba61a4434f87c9261e3fa2207c27d1fb50f8e1f183ad0df210941e58043097e039c038806d0d263f647fb80d5081d1a4e04b806d00c608bc7ed8fe31e1609f4228842303823f9c2ad93168ba7009461284b18136062c783442380c608bc0218097010e039c03680252562079c16f8c251fbe026c0c58f07260908be021808701ce06cc06a822f10450f8e27d80e7019201c4036806309d61be47d18f971f3210940468451072606cc7cd80dd04fa1bf40f384b526123e94208855b0b4d0e561348395096508be3698c252572079c09d80b907be08ba1cac4330df109a605a84b303da039c16780bf00e201b403184b104d21a4c0d9839508ce109421c83e31fe6400c7cf827d01ba06644138c2503cd0f8e05f8467087210940d980e700da018c1c6804b258a0f8c05c80b108b2079c6128823257e3e9a1f1c0bf08ce10e403683e31b6a108a1f1c0bf08ce10940d9807100da018c0cc80d5045e0f8c7f78281257e3fea1cac4b10d2600a496f80e70a9a156c26c876f071a012c3ac83950c96174c6fe4759836601b421284390eb202c422b848f1f491d66038806d00c61d647f7822f1f351d660d980e700e201b406e848f1f321d647d2476f836601c40368ff32006406c13e80dd096a115c737469380da3714211c42300524b7c05f8dfd08ce4c7c2354269859e12cc05a84b103da039c038806d00c61a4c7f18ff72032401c0d9838d0096037413e81e7184a1ab442381e31ffe3fac1348e351f451bf60d980dd1cdd1a4e16782a309f612cc05a84b103da02fc34986fd08ce3dac2278519258a137c25946fd89f6157426c86fd1c3222c237ec06d0d12192c6f0844f07291a4e22880e700e201b434986fd0ab620846f78dc51b9a37543acc1c1096a037413e8e6e8dfb02fc233846b1ed64b1426f864d0fb91a4e349807100da156c4108def1b8a37346ea8dc1038212d406e827d1e311a4e05f84671ed6112434785898c9a155632484de89f7032c064931500f512c60368029011a12c496f8692896312c4046806d09f6112421c844b1bce1a3a27dc0bf00da119c40584d9104220341da8de089630224046808700da36d42c48f951f4613ec25841e78de2079c9ac43f585b623f21f1c0e70ec61b9c99441e787c604ea05ac4b3059e07b401183fd03ce02d4275911700e2008c275910f1d42039c05f83f50d864aa447191290ab607a6233885908d502d60f382cf07fa07b401e84b300e202d4887904f0df2034c2128ed4816b079c25982a3059e07b40f480b501a6036c82840b58df210cc212855501691be605f80290032119c26c83d4816b00f4073806320a202d412991048aab00f407383f50d860e7c82b8253011a0e4c792904c873f039c1fa86c32552381c3628c25007a018c01280b50136062c0c98253220e3c1c87d41e983ce0b3c1fe81ed007a0a8c073806320a6034c05a82532211079e16783fd03da00f425980bf00c603640d981e70aba119c212844308921d642aa839f20d1079e16783fd03da008c259806303ce15540f486f9017e13ac2358f1f17f11be6031855507fa1e1c1f09068873f066499241e98366036401e80e7005200642a6855b09b20e7c37c83d5084a123c0f488e320d51be60d980e70df24ae438581dd033241a21cfc0d9004613ac1cf86f991c645c2275c8ed1039079e06c82cf07fa07b401e80230966039c03886fd0ab6136426e81e703d2238c77b881d22b507a606c839e83cf12cc2ad854d036607b407382cf00e2079c830915b0332374c47141e78966156c2a681b3097e07b407382cf00e2018c014801907aa1094219876f0fca123c832906720b611441c984b511c6239437886f90cf64c24356875f0fd610440f481e70f16)))) (q (q (ReplayFast.packedGroup 6 0x19545d6456d8ada084c2c14ff989922ac27fbd3450a421df27fac5690bc217327f9c6590cae29a27f7c91d098e248a7f6c4c909a625ea4d1c97d0996268a7f5c091011e06aa7f4c6590cae2d1a7e6c51b1f9a126a7f3d261089d3f962ef87bf23a53f8e084926d03b9212e325884a9fc30e6c20e4fdf8bc64c827edc5210efa46ca7cbc6711f2d3f66236849a8c27184c1b74fd790220dba27bc16b09ed3f561f387c89fa717544d84eeb8a463baa7e8c355264d3f3e29785231ab53f36250811909c93f2e2698cd29f8f14bc6ab4fc5a39e19d27e1c5691f453c1606e931a8e2717c438992591e093f069039224917f22fc9204fbf9ea649027dec3b924863d4e7a987b29f7311c47dbc46f1aa53ed61de83b919693eae1a38c349eaf0aac7ab4fa9877a3a527d3c45d083d3dbe7b787b29f4b149c34a4fa387ce132c33c87f10e6216327d0c5630caa47427cfc2ab0cc61ad27cdc7531f33149c2a84f97847e14da1d4c6670d410e9e1d383a88e2715a42f885ca84171c4c105405980b202aa7cac46f14353e4e07080aa9edf1d1c24548859d2a2212510c347144127464e88349152d3dae1de92009c0f381c5904f6387421072790c21d04e13c6626586749e274cec47a4f0b8c7a1a3a6e9c345139d34fe6e98d3e9deb26cc269897e9d333a642a94eeb8a4e35423f2ceeb0fc939663298e589dd70d1c1a18bba911b00644464c138686304a483c343120d3b560198021025d3af61a08a849d6f02a454fc4cf1c9219ea545c341151523c65438341153d23b6476834311e13a9e1a38bc386862f0a607c343181d3a3e1a38c689c97133c7254e8985560b22741c4cf0cea39de3f58e490f5a18842bc8e67840e09da725c4d119d11a5e32f83550d2d392628e87eb05363a224ebc34513ad018e2b4865500c538b63a387b29c5719b42d74e2989a228ca2b3c6550ace47d24eec9dd06922a8a459c8b31005389626784d119d5384e0e280f70305381e1aa8a729bdb0eb42c14dd386960d1c5134d3f93c60d2455448bb9a7e22ea6a2c34b148d350e3f5867694531fac33d43cf94520f3a6a0c65b0bd21a5269bcd371a8934fe1a58347144934de2f48d3e94530d2c1a38a289907178c2f88d40922f041448b4c078bc617c458b4b978992134c65e4a81a3da191a4ecc34b13d1272e90a8676922b48cc2454907868e2f3a47bc4eb02cd23d699e8aa491e30d1c5df48ed95020d0454c48d98aae481433d48d58bc2350a3fec7fd0cf1233e1f3858c919b0ee4901480b904a202a462c5e3245522ee4f08349154d0f3e4f28349155508a61e782290b0522ce3f6836e916317a478248858fd64892437c4cd099e33da434c3b91dfd2076411881c90af2a841a489da90a7214c1a583471431214e4e983491531214626684c11871211e547834513c120fe06180c104ce00c40c0483d8cce1a9241ac4cd099e130466c483386862402418c83106960d0c5034831950e20ae1a289d890530d0c1a58a00904f2c5c2f88b24904b0d2c1a18a0c90470d1c1a5834313f52086329865914f12076404881b86920d044e5481580322142406c4cd099e2afa405ca8d068a277a404c9cd068a29ea3f2ca95068229f23eec51725011f3e32f88f48607018418147cb81aa34da0f3c0d503cd1f2632d88c48f8f22147b147a7810e4a823cdc0691e251e5e06c81dc8f1b09ec3e3478b81c61e7a247c657091d037e04780de8f0f03a43e5409d808a02723bdc5e311ed1dd60218e348edf0a14775476b81ba1e6a3acc4550f2d1be6228878c8d73010c41146b181ee4ad219ec06706791abe069877a8c1b032403680730c1a1a0c34087750a961aba07fc1c901fd1aa608b923e8d270724709467d8b1612da2fac293019d17ce1a3834310e9174e26b867e8857214c04680870bb6177442d88650856215a2b8c6370cfd07461b092a2800f001c000800f03a1159e73086788a8f49bc03b44fb8c8a0c12277c38d07d913ae0a48d8b02d112f61498606896f38b435c44b386860d0448d44ad919e0d041a28a18892b0d041a28a1a89270ef4459448f898a11bc25e448d920e241426889148847144c24e440f8cc2195c32e8dac81ff03fc94e40df80da037c27743dfa4ea04f21cfc15506690e560f1828904650b8606f8e28859f11d428242a38ae200da141c59903f507b61b88ded06d507a628b8bf8819700f475340bf80aa0212038c6550ac6497c33b40639dea19da013c58b2559006605f807100de01b40f682cf054600642f9802700c60ffc01e83fd21b643b4275904901a6032c23392bf084a43e42c5825321a6027475b92ae8197009c00c82cf03da01bc03183ff07fa43b403685f309d64124080816121a20664719881a80c701bc03685f31b7a3f441fd8fcb2042124c17088cc804f01bc0368019059e0e7c0138fc1017e119c1fe81e900de110c8664027873e006416781ed004e00f41fe83df091a0a0c065842507be01bc03685f300e2018c346850f2616110c21a90d7208a431c875808708a212b486e4283891a11240f4c3fd07be032e037806d0be64cca013c39f017e119c0f6801900de01b40f48f930086021c0388fc51b7a0e7c2f982cf0196018c01384251ed60e54287843526163f3c7df84510f4e099c141439580da01bc6de839487cb14740d641e980320e7c036806f1b7a) (ReplayFast.packedGroup 6 0x38c2ad8466a327038421c80ab0042106a167c50d059d464626d91e68ec30a6c3b04e7b8a3639ea40ac81500324bb2457c019115d463e23784b89df33be433b5189896a454a8c2cff10b16403a8c0c2a90d6945d63d687bf116e45ce828820704b609c2738ce710fd50e5e2ed83970b0508061008266861f0c3c16950cf8152433a829c51b20a5212e340884a845317741144ec78bb23b1a06fc1cf01bd206e1a3881a813b035c04e477581aa1dd20bfc51102fd45c6335831d227908c6034823086b706d41ad47b58b161ed40135169836644228b3c71d0d9201dc0028234a2c3199c35082991079457e8958386a2bb19342718f44a2b7041c3bf91598d7618425d8cb39068629ca4fbc66d0c061a8a4a1cbb116a2250c4fb8347064a29ca5d8c9f70656250a4fbc3891286450c5d8915913ee2d9c8ad85b917162d9c5d583f707ce462a8adc4cb171527de5a8915b0a2e27da8adc94322862ec48ac86810abe15045c588f701c62d9c23484cb0bba3d14347515992861a0425f855b09b22df45b38b8b0cae19d43f587f105361aec0838b7108ba2ebc2ee8dfd0c521a848a2c5df0c21450e333913d89ba19fa4fbc34913ed44ee3408bf8a2631364211512d93ee0d245a8512b86ca0d8c0674e2586c60e1a69ace25198e134c69a51298a46487a892c0a104ed18260668608a247023c04a844ea24305041825117a22e31aa88dd2950d894466268897aa1df13442628cda8b5316a432341678a2e059c2af81cd1cad32361a38c8ca1db0f4487750c588ea11e491d4eef835a06a40788eee9f9f017c0974d77857a48ea654cfcf21da35da5dccbb91951103e20790c4a22f311c2618c7aa18f06b40d4810f218d42e685c84c509a230e288ac3c908ee1282863c091006d05fe0bf90c6a227152428351118182119a887c34d2385442e0e28144a107071c91d460d8c1a06a40d68091210603c498c805f00f60e6c01b5101a2022f6c2688bf0a203133c880456b883615ac1cd8582a213039c09d5107876a33b2882c29104cd435e2e48260a10700d4018927d25be01ea619c3051c020c025dccc33069e2ee27dbd0831f6e34c2338c17d0a090aee33882bb0c8d2d5686b8b54a2070d4459449a39fda268a880c4d317a943ee18280fb0c8d43e60878036a1e70adc15c8036a1df0f2487742bb857643ca87ac1cd02cd43ce15e8036a1e325e4267897ca12701a484950ef824a43aa872d153202645a4872878122452d565e7835916a943b62938d5297a32f441a18aaaa1d7488416b82b7006d437609282d8a1b705f40d350c1a18225ca7ffd0dd21b63ffa874c11705b1438e2978bd6a1c30d441aa8b2ea1bf133c5964c8d9a4a311c63584cd1919349669284d1099e30f286ecd031a9e13346cb50db89a2133c67750d9a2fa459c1be9120800f01ac0034bbf977e0d645a250d786aa0d4459e40f58a2e26c2079c0f301ea191a869c51b035943460e481a8a19f147470c50cd8a22140a865c2ad05562cca864c0cf01421f72863c47d0a09431632a8d66a187145c3474273814209ca860c963098a25924cfc47b083926164c2899ea17f132c5754ffd86aa3ff285ec99b09a2260285dc4d1132534a669484d1098a335a694ccc7099634a285ccc370996317285bc4c3124526164c284c3135542d62b291f6a167194c32b8d70a163194c32c8bb6a15f2a4c0d350a584b610242e850a38aca172a84ec31f0711426e83b82d098df11c42378c6ea11b0ef484648cf8bc2233a757c7ad1d5d426682a82d0a12b0cb41c4508fa4ce22da846c3b9197142261de9088a1171d1c9005089877232b2843ce810d41420e23884731a59420622f80cea0ff146c24e507d8992349a2b7c5e324190a8e2b782a2a0f71de42434fd9875a3f627efc3c5094117e62fc84ba916722cc7ef4e598bbe1a823fec6530ff9200e9938e5910052e1632b8659170941e6272849ca0ef084410f8036a0eb195c32c8b86a0e70d1c537478f8f1e3c0a792c7550d9d1c3e79281e30e1d3d5e32c8f56a0d719d48e78f2ea0b31eb414d8f2f20b2121a834c6650556189a833c3b715691f863f087aaa0b70c4482d50658a8a20f2831c16b034d3a762668e9ca0c31d0c3d947698ed21e92810c031204141762608f6a9fa714747e9505b824a0b4a82cc10120af081c16b505584920c122bdc3ad0af5414e08c84db093941462b285cca09f48dc75747958f2a172a23fc03508fd41362448e2d2481412e1ce83d6a0930e940fd5047877a0f8c822ce2d0af9410e1de8fbea043069c0d4901f80ae04ba80ec66108de3d725cbc657172d406e2ef851f07511f4e14985450d4d1df607d81468eaf1df427846138bc6184a392d26b0ead1c562938d408567178c34b42b18e2a1f4a083c3b52405005e15982b1002e041a214c471081613341da848508521c943bf501988e2471a1eac5e30c21007e00f803507a940461e38582a00f133c268897c9dfb3bf433b500598d60d1c57050038ad217c42e64fff9a76134c6664ffd8bc6470a692cd2518c120364068abf160e1334570480d9ffa20342698aae9ffb2ad42688ad69a4b134c61b4b978ad217847d148359a4a20d45cb8ffc9a73349441a8fed133d349669290031ffd34966928d3909963302801c4c509a233427ffcced0986356a7fecd2d098e332a7fdc6530cb2)) (q (ReplayFast.packedGroup 6 0x161479c80490c961934344864f0906349c4638ad511860edc1d882091dc23c5c682827d04ee02a411a8a430e32040c35640cb80fa032c12b8f3881971934327854680fb21240b38371018e192c32483ed00fa10042e2859f0b32094c2c28ee91eda3b1478f92af24de032a03ec849018e1ed403e86c90dea1b0c94d83ed02ce0dc432586490d1217142cf859904a616140f78ee9090613542a688ae83df192c324864d051608d411b81ef03c63b142418ccb1eb6330a145c28b04fa3cc21f6c84902ce0dc406387b50c961924975807d0d864a3494d85c5049a094c2c283ed1dda3b2479184ef83c60fbe13e823487db13bc1f783ed1dd202e400a82348a8f120c43d43718f6a193432583d3088e10941d6837107fe2d242a38ea51c2e1b1445ecc250d710dc6326864b07a6111c219842500fa1b0c362928d184a2d2445e86b906e122f670b91a11c35059e42480c70f6a22f40b345478c96193403e807707fe034c7b086cd1c2d059e32586490c9a3ce42e283d30a8e3cf41ff807d0d8610cc0b345478b0a234c2cc859f00b601847a68ee11c1e3afc95780d30a8d22f6424864d0c9e120c200887b955e0d1c61b484990f621246ec8de11b92031c32586490b8a16143da8689063209346e68dd500d209f40f182350e3209dc07084690872379c046838f0d5a039c0748dbd15263702457c46b08ca02960528276909321ec6e480c70c9619242e285850c9a0f4c2128dd9049a37346ea827d03c608d438c8721184a1d7c04e8db500b621243e68de290f7094c6ec48498c96193442483fb0d9a3782424c64b0c9a13bc1f68de107160f623dac64b0c9a00f4021804b1bc236d4366c44707a514de2238e3886e33a948d08ea882cf4a348d08f40818f39d496d84bf02021a2c324864f06e2031c4248aef11ca4b7c958855f0392395a063c0c725b63234080868b0c52193432790b9115e059c36686a50d46150473f8feb1035059e457864d21720dc406392db0c5218c43da83190a6e4b6c25f8f3506a2093c43d8167136d1ed632690b921c2470c2ef87b486e3031c96d864d06e21ed42ef86010d9a22f485c90e1238522f6324864d0c9e37c488b47b58c9618a4324864d0d4616e422e83f707a61b343da92eb19b11ed63da848309a23d445ae835917ad1ed632692eb19791b36324864d1ae643bc69743718c5218c411e8536818f4b6c646864b0c9a031c18c88af0b720dc4148829505320fdc7708f4d1e7a11741e987b486e312fc77c864b0c9a0dc4366851f0a7a033c22e88dd1192235c45e87e111c11b3625f8ef90c3207b2063c4bf25b63be436680c706d53be634581cf0abd1b3625f810121f6323431486cd1b061a841b646cda5b63be42dc83f70d993be622e8ef88d9b4b6c32692ed25d632f42418f651ec23ce48d082570ebe378478f86cd01954bb6325864d08ba0f4a975d2eb1ec23ce41ff82571bc14bae1fd84011e7a095c6f152df8c921934696810514994b6e324864d106943ee0b0825702c51ed678087b51e713236231864f0c9219344068e7519193bf61a1910091a7192c32687cc9093040434586490c9a193c7f5884911a537c61a38aee936f19343278a83140604145f743838ad2178477e432d865a0e0a4c6c5e10c21242e485898d12d20c7c96d49b58c9a37c2485c90b0b7626da4d7c3690289242e48589b4931b0d044a8493d86020c140e590fb0289242e2da89b30aca4b7c3408951068a0d0c1a0890b124e25a432791b323e24cb449e851b0a22263432c82af132a26bc1de847124ce490296fc5dd25bd4b8e74a8e92a5b74b6c49352df8b72119296ec0db06ad4b6e1a18950a5b314641e5849a910b0ed444247b186fa09fc3d846c78d8e0d5a96bc64d0d064c1a96ac52326411a6632b8521241117e632e85f90d314b3e26c84a29fc7039c0d98fe2a593142c28b81828fc311c42b283bd0aee102c3f052c5a48613447e2521380be126a8f2d20108de484a7a5c4731e951cce2f185cc8ddb1c6495586ed0e66479295fc51b09414ad61868ddaa56717a432d920ca5631a2c0d352ad851208da950cca117920d645a7467d88b219f294ec4ab22d14a061498266a4fb44ac35252718a32128a77cc1cd083a00cc0a547b587f60e340f584590f691bee77c86148daf1bec36b526d8de61cd292fc64d0f89026601d8098a4b303ac09d525581d605da363c6c7053d48fe01d8078a2bf118c8af523d8cb2195c5ae5237818211a2914c1c90301487e94a870886bf07941af521d80660f5a381c03500660afc1ce46d98e061b6290aca3d1466148c518510b81ee442a8fcc05123f1481e00e8084a40b1d741f5800f801e00543d751ed88b61542173c06700d20b9a8f4c33504b1474e2eb82708d2b142c29e85048a5717b42958694a39f047c16c48038992200a8dad0f3006e042c16951b386c20e128d5c6550be21a528acc6830a2226c282dc53502ee4a543cc4f87876e22c63088f870aed201615a905a867322c419c880491a31cc4402472991a219d219cc5e922b107c619c81f10e524d028b9c5650e361cf48b98578a21f178c8878386a34f1a0c9784eb39d66172a738c4c51ce248928d2c03d01d2063406c8177223601e28d1c457256501b6071806d26194686228839307d1467e07481b102ed46662a781b70f2d1ba601e86e8a32f) (q (ReplayFast.packedGroup 6 0x410414b902d048a0a4c81786e105b6072c0a44245801a00548208297205a01a407b9027053240d4149902f067640c4803823901120bb407280330e324aac94a876f25dd0616006801520820a5c8168293205e07ac8189007053240d407b902701f603e41768df91bee16142d090391eb6061411a4015a062005481680f7204e003414a9035051e40bc19d824506fa40a2122d00706be0912128d0070b164c6c12840158066168c803823900d203dc813808905da4bbc01981cb23de40e42c580150f520b6c71c423981ee16a4813400d806608e42c99041005600940e580cf01a2169481a800d205a03dc81382ed0b16116438e45938e02169481a80fb01f237e46fb85930f051c762d480890f52481416d8e408e0300ac01281cb019e03442d29035001a40b403480f7204e022407d82ed006600c434f903f037a382481d84531e2a4a7c397925d04ce40bc40b86e10b0a0b6c303836b0c1e0ddc15390308b4b1c7438085a50b5a03dc813800d205a03ec07c80311bf237dc39585850b4240e46e08f5b83760bb407280330676205c3b7c17b08a213a439ad26120751cae01985a50b5a03dc813808905da06ec006902d00d200ac01281cb019e1cd494f872b0062099c81781eb0edd3826930841d0a1e141239ac1fb20721cd4228903a8e6b181c230841c8e3b1694176800d205a16b439a871d006240a4818837d054e183c30385850fce3706133902e8b5b009401581cb0b591696012802b039616942d6c0d1019d169682085ad001a40b401985a50b1633660fd90388b5b161482085a581ee409c0dd800d205a0bb40188267205e205c01985a388b208e68f79038801b382407d80f9006237e46fb8243001a40e42d285ad0c8d0036006802b004a072c06780d11bee37e407d80f90062090c2d1904108b201ac07b902701120bb42d48239254916a60d8902885db09e47ad904100623364176859b04850bb666c903104fe0bb22d1c5a30b5133660a1902c8ed7036403c4287850e435a1efc2df07be4ab20e5cfeb1ce640b403481af0ed640d40e381cf2052409c81f80d90112072c81c8cd9169240c481b827d00824a9266cc45b08a637020e5c76b206a071c8138089039e40fc0e590251ce640b40d78457096a424c818476ba06243bc812902901b207148138089039a40fc0d780c106fa408c0ef854d08d639cc816828900d206bc30786190ed6410466c872ea04743bc812902901b207148138089039a40fc739902d051201a40d787070de61d8c8b384570b0a408c81c50ef9ce640b4814882d2061408e22985cf2075401e06d8feb9be23e42176c2ed20693f16126902c812b116422a8094801b00347c84f5b850240c23edc23924fd092e0e5814a847300fc122413f871e104a006c24b2065002e0df806705be002c9778dcb2556004411c400b8016003409f46c784f61f6c3634245a0660914815425184a240aa73fc1b504fe1d8a037c16100dd370681d90410b32173a0b0c1572065050e13e903082831a7c2ad8548812b39fc81c406f8282050c03780e302c101be0a1806f05b640f46fc8df71b823e440b482f105e60bac8168095207202e61d291ee812b02c405c83ff08a2116481d9041012a033c149902f03d608cc937807e9e6b40cc178902c9cd70e747354f2b82964092036c45700da40fa704c2f120650bb61769032902f022c81143eb80c237e46fb81af036e06d40d981b1207e40d481290270ab601bc04880f70a921514549869d09fe0bdc0fb8e08800308dc3d4929b0002205a00ac58b08b24ba495583eb002a009a77cc4331fc101b6228903b012a01b2754cf9104a309448194ea58d6e40e273fc6b7207539ce12690329c83072c71cc1491c3740cc0a9c15302ae3e441ff903c9c130e7401b4df184ae40ca6e0c1532065165e2c5838d08b20fc22c9c5970b252f4605081ac932b43c480384d3132923be5e8834111dd30ae2eb8370975b4a84615834f17592ea65d48c99069e308a697cd2f169a0d645e34d2f86aa0d4459a4bb9a5420d541a88b3696ab2d545dc4d2781b2076a48bc917134119c6288867098bf317c6258f4b18b912ce2598947068e2462682c953068624a266cc45b0ec532360698f2a98fb017c09848d380b6234a009c01307d1300e15f8646922f245c4994b8381c211242334ab986aa440a4dbcb8317ee0d3c63649ab98062e441a78c7c93270d241a089fc91cb0d1c55c417581d61b4c36786d5257202ec37986df252205d2470c4dd0a85235e09288d682c305a4704816091af146c7f548c988de131424348c38bb2230a463c30d244d1fd604780930fe91ee604780910f71230e28c83cb224522be28b91f08f2b102c3ca84f0818b031404a8091222521ee2ee91d49093063c0ee42bf806a00cc15f457b88da18842bd92be8f6b086487446f5806611ec72092290a05151e7e2924087db046447943b18bb639ca1b8c21904e108261de924083df192c324823f0b89040e2d785c481031eb42be40498102012488c810282cf0d0c4a741038c9226aa065c43901c211a2063c4d112390206024864d132501f69338576809339d403e80810092234c326864b07b20e6c12b838b018e19242e28255049e161475f8ee11e2e3cf47a081e304fa114411a92e507e1012603e82570c92031c03e80cb0c96171412a824f1d7e) (ReplayFast.packedGroup 6 0x4d448174007802a00048128df11f22001c037902b00e61b24379806d06ee40a40d98d2702921e72036cdf11f22072c037902b03c6001406880c3002a01cc361929b04660b6c81886c7205e08d4000902500da23f411881b9204d01ce037902b1be23e4401f800501a201da037c253206501b60009025000a03446f88f9101160224059902f204e0fd4939401582f600048129035037e00140688df1266e3e42000c0070396052c79a800120720914818827d1be23e440009039000e072c0a5814500de00140688e1b096d000600381cb028a058400381cb0296051403782db000a03446f88f911bf237dc814816920620bc417782f305d640b481a904904fa06d42c28000800b05040369039050608e481d904100da40e40e58073000a097475c902f0b9239cc81681eb012a40c413e80070fce1c6439092f926121c4413285fb0c1e11a4212841509d205c400a4005847240ec046800500da40e4141c58507ed001604a90311ce640b413e8df11f22401c032800484bb40d40da9028847301b47524095812a08e2128c59907ed01b600381cb04a202dc036814500de052a128c0070396097416d8f2b004a094212ece73205a09146f88f91206209f41289007096e0ff481b83ff207a377c81583eb20510946739902d048a40c413e8df11f22401c00381cb00da052c16d8000848b162c11c406d80da08e60a0904080db08e42c28df11f2240c4739902d204a09f480381cb0cfa116403683ff0032205c25a903d205e40fc2ad846b0a923ae436e4239a06239cc816827d1be23e448038065028241042c5845907b6001600287ae82b310cc234415385024bba0a0d0331f8a40c48199029200e18640e5827d04ae094c7c8902b03c6377c1ab82db0d861b2c94d8737046a05040b78585206a1b1c25e902e829302240c58f07204d050614c816f206901fe1cc8282804f11a428a846a802b48ec813400d836e3c52005c37d03bd001e0198d7d20720054813800708ae114411c903e800f003481282ed01ca01fc003815320521bf4818400780fe001c8168d7d2072003481282ed004e05040a490410b16002c81a8291205e1f9c390875f1e3a165c81d91d9206d052603f8007205a003481282ed01ca0a641499035205e06fc16f8888804f01fc003902d004e40fc00a9027001a409417680e50a0240ec04681410292410414c9035037e09720a4c141002a409c013903f0a0240ec274807f000e40b46be9039001a4094176858b0016105c81a85c9052240ba03fc07f0283401c818407f801a40940128245001a40940a082db029240d46be903900ce0bb4977924b00fe001c8168015204e0034812806705da205c81788fd06ee4924818407f87ce01fc7f54141829240d46be9039001a4094255903d004e40fc0e58251028241020a4cd7d207200348128007205a019c17682df02b2054c977924b25560a3c1f3839502923aa4815428f85da001c3d4902c84a3001c8168d7d20720bb42c587a9048b009c81f8015204e00cc1224159804e40fc00a902700660564122c08d047340ec280926082b3001c816800d204a019c17692ef2556056482082930dc240ba0accd7d20720bb42c58236800f009c81f8007051e40bc14b904101160bb48189007001a40940338295206a06fc372816d04721d8c38381cb20520df40df81590a8908e600a90271afa40e427485010df240ea012c1b32051001e013903f0b5a00548138d7d20720034812806705da00cc012802b039640a406781b301c63e4400384ab207a156c2a284e90a0240ec046839326b249fc9848041007e104481b902b084a0c0a003c027207e00548138d7d2072003481282ed01ca39bc003808d07fa40ec81b850123b1009e013817b9ce640b2013c0272061054e018808b1b8101b62c5800e804f401c0069025038235f481c84b505da00c4007858b2082009c0459281205d009e006902505da07046be9039096a0394737400f8eba003c1f84015a062401c006902503720bb4044806702a61b943868e73205a01b416f903505b600540139041039621cc81f83751afa40e40069025096a06e401986910a7613a4276873482a700348128e73205a01b416f903505b640c400a8027208235f481c81cb08ae21cc81f406da0620054739902d1afa40e4006902502a640d40bd806d1f221e04814417ba062054c81a9007004e41040069025037202246be903905da03940e58dcb096a12ac81f81412079054e00a8e73205a003481280250056072c06780e31f2220b48144015a00e009c8208e73205a003481281b91afa40e417680e500660a641499035205e0b7c19d80150ede05ea013ce73205a003481281b91afa40e4176858b08b2009c818900704720b7c0a99034804f16b46be903908b239cc816800d204a06e4044806705da4a7c92e903104a2009c7c88005800a4a9211ccd7d20721164006902503720bb40448e73205a162c3d441858ab615120bdc00d204a0224033833b06b640a20a9c291206240bc8038816829301e40028232802b1bfc95581eb05be08ca006c033030a33640068015208240c414b902d00d203dc8138299206a0a4c817833b03d6401c11c808905da039481982571f2205240a9807f20521b0c36486cb06fa1c8c3a080bb0ec61bcc39b82a706ba077c132817b08a21dea0a4c00d002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9da424c6571f4520b608c90d28fa70d8c3e9440f8ca6103a40bc6d913091fe628890da8fef0e641d184a08fcf333c673852719b908ce28082328fb7017491147bd81aa21220dcc1b924b11ebe02d839b087a0f5a3d2c28d26d51e860e38eb889f718dc27d472b8ac61314395478ba0ae15f23c4c3bd099e4b8a3bdc37f11b11d0634192ca8e2b11bc72441db83b623d2203d06123610eee2b1905d1c5a0a0a197c52725a50a762eb89b483b70a745818aeb03b6132458f84071259076e55d81db16420cbc58f829d16062bac293865d0d7d0cbe0ed8b2115d60cbc58e829d1606149c2a887a1237e1c541dd440795d6076c590829d1606149c1978b1d080e2aea0edc29d065e11940ed8b1f0c921a043a0887b13bd076e5758657053a2c0c264832f163a0ddc43088650cea1fc43f986bb0ea6184430a85510aae47b414080dd0a521d8c3838a8d068a076a3b7c5ff03a11d7697b8898865f0e1c4058aeb053a175c581886310ce0cbc57b86830a221a3c314875d0a3e149c590927d0d424494139876583ea4a023aec29d0bae456458f83c915ba2bac3b28b02865f2bac3ae829d1606148419785508edb1a044da432f95d60a74581834d0eba1e943d087ed237e4c9c590836114e624b41c491bd065e2c7a395c72b24011d9632b84cf24111d7614e8b03098e2aea3a2c5490e6b03042354407853a2c0c20388070e2a2c543a285b309b62c3474e8adc880f0a7458184c70f790a765758407163e0a74590892d0e3b0cc48a1429d880e2c7c2dd8abb080e2c7c14e851f0e3a2c7458a83e70dca1704586453389ae12720a2c14522e2052a279c72b119903ee28984d709e645c40a280ef01f6108a279d28b1b16127211fc4d91cf508f611e823f0c0d101e405829d0a3e14cc590853d15ee2bac23986570cee1fac3c884f302d6101c56e851310c6219c47a8669870e06a4050912a880f0a742998b210a7a2bdc57584730cae147c26286790fd60a6c3c88f4309e606544ef8517080d17b62ee89b48a670a7428f8fbb069a2a341a883871549101e2388f4309e60404831429d853a24b21ddc5bb16290d5e09483d6853b2bac1dd87651cea2a947038b210cba1c7458e920b0bd22c5414e8b1f09ba19a446f429d8e3a2c741dd8b210eca39d45528e070cba482c2f48b150bde17b455d886110ca1d747dd87f10a661c7c35d8615053a4bbc2da924b161a132c39a84d915ba21a41dc8357080d1cd639a855e8ecb4cf4552831507111d761dd8b210cba3c6455d47358e6a39d455247458cd21c5a39ac5170692277a1ddc7350e3a2c74431886707762c7c26b883d22c20ea455d8add0bbe2bac8ad8acd21020d9447a43bb877629cc91c88f487771cd41dd85df0cb21c7458e84bf0bd7204433a43bb8cb21c7458e8735097e2184432925715d62c5491787f10fd21c7c35d9211125a136455d8add07ce46b423784050972123c1dd81c10c22185414085eb01b64a9239ac7350abd1d061a28a8c8e3b170c58f88f50e3a1cd628b880a8e3b1d04590871d0abe12fc39a47418e3a218c4338463225618643534735a44a1fc438f85d7157616fc586845d159a0edc442840715ba008c92f472f877a3dac395ce2d0aed1c7622e8acd0e5e2b7455d83b50b862c7c38e8af70a7a2c847388aea8e3b1cbc56e845d159a2aec1da872b07c61d1c3f985c30e3a2c7a397c64d08ba175c397853f039e107c03d87c48e5f19342eb855923e24b5c2a5472b9576170c85f8b1e8e3b226457547118bb63c82386c70d1b5617c46d7470d8bc617a46d347019b5a36cc2f08db08df3021c03280d325751bb60f180d7008a1bb2374ce050a0d0c063378301135e0c12372c5631a8223443e446e18bc61b767579240845f17a411746d98db2132c85d46d992f213144bd46c78a32126a2cbc4970b2d19f614a824286230c446ed467185a218e433f45538f221e8c0cd85528bf70abc3ef45ad8eda1f222b8d05309b615c22d4c047077e1b6404d45a58b4a1a7c0e7829924ca0dd22d2c299039e1fe22d1c1b303b916860c081870392140a002c4550009165e02f8ed507b1164e14a8dbe8af32adc55683bd155d13564878999020a24aa058c4d50f121d94946870b07d202dc05881dc8a7719b435245358fee1a9225bc34f06b2312224cc4530a9e14d220bc40123324a643b5441581d21ba21fac4531de10fae032827d25490f6e19083888793175c96b43959d16089c0b0435f80ae3e4a1aec05701550d6e188922682f7089c0bd433d876e15943a291f682f71a340bd8eab05ad0cee8708b46860732a46cb42f38a7e19c2178c04701aa063c76d817685db056c3c542df864a43a2153c543039e1b72149c7ad0e7249342bc428fa1e60b5a141c3bd0aed09961e680b484bb086495a42458bba09da094c033004204a211ccc0f15f908ce0e48544845f158c45841eb88ea194c76584a1097e072e1d6854682f70f241e8849921d505c615c810f1d9d05862ed858282a700fc6f4414987ae016c0d641438b7e11920a0c3ad0812433a059c4c51ed501be31c863700dd0256314822e80e742bc0af406f824a0b5c10392bf075a15f2036c225024e0b5a012c0dd02a5005616f833d24ea4ab2003c1c7034900161c78ee6800305ec0a18095000240940128007205a005400280d11be21f6c7c840158116) (ReplayFast.packedGroup 6 0x2d622e5c2af055a2d641858aac89e31dc435a87c10f5641442ff8f2e870b0d045e94361866e0d8433485b9070a33841c284f1198e332c66286550b9607445ad82af0e7a159420587710dc61f0438d85d1116e17fe12d820723a5172e66385650816177c85187c10e7a1f843ca44f189e233f42b28471077a490466787ab0ca219bc35a82af16d513c623885cb2086333c262866f09e233522e5c3bd19f61cac66b44f1877a158c32a872b00fa0abc5ae438599be330c67b847119e6102c2e58cf10bfe496c0e883850a3e2d8c27887930fda46f22e5c47119ee15a432a85cb0bbe07441c28b63108717ec74945cb88161e542e5851f0f8248e43b882af16c519a61b08e73066e16e433483bd1086311c620872b1871210e1a083608cd339c41b0438599ee13146694361866e2f745ea8bd917ca0ef42388be108163a1c5ef925b1c36147c1f1921709e10cde3348337195a2f4c65a8341186a32ac2388cb10aca0d0c7578385155a479c1b084bf16b20abc2dd8cb30cc63df435a810120f519a619b8843116a19a465f8ce30aca0d041a18c3b15660c8c8f384bf163a04047be47e18ee2147c157923916b519a619b88b50cd21f8475588428cd322d419b8843198e22e41a08343068a310c0ed8a370646479c1c284bf06ca411c10390e905a23a8c33484e0916b0cdc4218019116a0d041a18345187e2adc51a8323070a0d941b190c908c9210e5f08bdd17aa2f643f0c3bd08161f8480d8842866f0cdc6568cb917a632d46558cb108e215941a08343186a2ab41858b590cb217ec6a14757855e018a19bc75717aa32fc6638cc319960d0461b8343155e0c2c5ad82af0cb20cdc39ec47319790cde2b2840b0dc6189c39e874d1ca60cdc8e34ccf88160ef478a47578b8a3b7c3ab83bd1c4a339467192410f661d1c0598cce9c4b171476f875706823bc41a18345077a19b4712840b1e2b1f846f888429c4b006433688b919fa076c51b830b16ce19643c48ceb0cd2389486480c1039249f2778c3bd1886102c42187e11397177c28f92568eaf337c6798341187e33dc1a18ab706162d8c32c8757139640623abc8b50cda0d0c55b830b16c619641a28a35081611c40b583370cd233a426787570cea147c3f58fe50d4119a600c85170cd13b9e8a292569dbf2f845ee8bd917ca11c470d90429db70d04622447f806211fa514cfa914513b2e2628bd69d0f0ef47434eaf86820d0c61a832315593aae1a09095186d338665f8ce519c242243958cce9d531a041a18ec3155d3a961a18ab69d332f7c743c72b17ad39f67388bdc9ce70d0461b4e71868230fa730c34315653966665908d19ed39260eb897c9c8314f43504e398032426a38bc717129138b629e855e9c372f5c2628bd49c1b010406c92fa9c1325f429e89868d8f0f143634e078032048487c48cf8ad2233a40ac22704ed006640a909d003137e628f885e9bef15443088df18a3e396234cc4c90d3136ce6d982d69bd3049473e8645257d377e0928e7d0c8a12726e0cdc105ad376e28991f089e70ee42b184f29b97081c8db4dc18c8a108a6dfc50d1dbd36ce32284a09b63086473e475d89921d72446c0a9048922063bf85631e6d1af635e88c890ef049495f864505a51f262b183e70aee22043e44019911a00641a088769b5b175c76146d188ea1b423edc11f0fb536ae12481029b4f0a4454147db86423df22f2c5e50c21124628d84a281e7193407984910fb5365e1da8ac898f742e463d84c318d523f632b88fc9b2346e42504d8d86b22f326bec47d1af9362e28b81a69afb11ec01b4acd8d46152a1c1c655070527464e883471599278e1a2834313c534be26589a89a4f0304061853d03da1a9a673c34715793376433911b0e19336e2ad846499b313144ce45f5812617d2607c0db00ca0a0422c92a497ff030c2344ba99f8e36425c8c5230a42336a5c1d1bd23821a5a590d22f1cc23fd24a2c53d24ad24ee35b85ae9227244c082892e927324e44a284c5127503f60d281ad0a22420a064ce0d01fa032428786f521e51c3601e80d900ed1c06386870086170d841858384963f191423b847920ee39f258ec3bd1ede0a0a3b0c0a90bba3f9a201c4c324061d842014b158ac647da586c36713ed02e605c85ae96074b643208ec68fc7131c23985210fc52bf604e92c125fd2bee55c8be6853f023c137413180660084098421b841e086c01b41df81ba0a7c93681de87bf06fc1ef4af7992a0d0460f4aeb838e14d256ed35104dd0a261448285227d2b361a58a16957749ec281435186a21ff2552cd2f17512a365e3834914112a0e31c86310c7e19141004847908e0d0c1a58a0e94e70d1451a49df89a6298a125c0f90495061e2d0850881fb03f40c349b586b24c9a4d7cae706862fea4c2c98515060d144ea498586960d0c501492d86862ffa487c34315f523f632c865317210dee3fe837b1d3123d62918fc0823b32a46c6410d821a047401b47bd83621ef23d2c1c30f49237e2618f9a91b306c48d244178082105a468c65d1f491bd620c86f48fa703343e948b188a24c42299c5130a6522662ee91a68f3f056c3cf45598ab22e0a444c5191fbd1ed619287b4910b05348fc487381a648fa434c4a72345219e0c6919e881f19cc20748658a1a3a1a431c1c524a114de07085368f87039c3e148618bae)) (q (ReplayFast.packedGroup 6 0x495c51d4669824a146c25083ad0d02193434788d7111211341e68007116e14d410386511dfe19a234dc69b196748dc29a4a3b84320b5c31c86a10532181a517c51b047e046426c855f01fe069a249c493120903ce51d84c5145d006600c80f2996300646c845f5803217d2656c0191af92c7e00c8b1e8437006410d410d803204323d0c0190f4105ee00c817a851f0064147439580320e52151c019054532ae00c92bc955b006473542bb80320aea539c0191d1528c600c927c942b006489549cb803246d24cfc019218d230600c90f29173006487648b7803243aa45ac019219121e600c8eb890ab00647404851803236ea067c019019d00de00c80368dbb00648dc44f78bba00a2249c10512390c8e1de897686170c2c50a834b15290c2e1a38349139d064629e8695133e141a059c4930b86064424980b30a1e17543408ec30646154c0fa80b389260c8c0c880b30dba14442eb8ea88167214427b832314e60d142a98a3b145628bc51b830b08de02cc32b856513d61de415786b490a3064424984f706461f7441a84df0a220f4c34085d71b5a47c47b383430af1210e6d68ea48fbb006440f915e89ef0c8c27b87708f831f7461a477186820d1450a44f783220c8c24987711ce2144434085d71b5a1a3c1e9883509be13dc7b347718926064434081e90032207c29e862f0c520bcc84344f7877a3eac2bc4493832213dc28784930d021f0239ec5630cc2423a27bc4f7212a124a36ec345145913de1918edb09ee124c19181910dba14f41a08c37186a30f442887708dbb13dc24983230752177c1a08c37186a0ef436e8c4289270c8c340884309261cf23f6c5dd23e11f561a08c468927210c191819109260d0c44c8abc89e3096c8ef44939086124c19181910faa2154278851f106a0d0c43c9277247a4822278c83524721a041a184f10fda196444c8a628fdb0d0c43c86751132154c2ee87ec90f3226455a47ed815239da3eac01909260644421850f0a7a207c42a845f10f249f489587d50fae18dc32886a70f7e1fb428185df0cea10248518d2890f3006422f861122563d7a42ac191108622643f248438646210c42a8cc9199621e4660883506862abc1858b5b0cb2331c33a87f10fe61aec3a9898d0c2215444e58cc490f321546658cc91086064429e886f247212fc5ad86590cea1fc435d8cc71dce2634662485590aa1192437c50b1c5921560c8853d1086124c1918343068a215465c8a3b19fa159442f84bf0a16410c58e846d0202140c0658e3290ab14f442a84bf098a217c51748558a7a28a4515885f0712138c1908aac90870c8c739849306460d0461a8c47077a310c92087b30e8e1f760598c388bff045c47944f79ce20c8a249c3231d4a0c8c6618341187e33dc67a830b16c619642498ce909ee19d43f887f30d761d4c30885510bbe147c67992570bc233c2249c323068230fc0c8853d06460d1451a885f07b6138a191c3230b8617fa191c5ff17aa2f740c8868117c6124c1918bd30a1e1f062ee89b08e2f22645e943238cce0c8c5ed8771097e1c5a3b8c3bd1d2a1e8c3ea855120361842191c3bd0a1638b45eb84bf24021dfc38d92f30645124e2ff86490d022eec3b88bdd0bfe2f540c8846517a6199c29e850b1c5a12fc5eb8f6b0efe1f9438d8be10926081c91b92b50a6917fe0c885ff0f8217548d38a7d03ea0d2c4fe47c183222f742ff8be517aa2f4c3e08bd5077a2f9429e925b1d311f065ed91010f130ef43c4861d0c3e3d4c2bb45ff97ca2f740c887dd0f8217fc93b8b288bff143c5ea88790d0219642ff8a7d0bba0d2c34789fd0152210c7418bda90870064314853d08be49f22ffcbd50bfe11bc5eb47c18fba2f540c88bd30f8248e429e84648fc33ea474947dd8fca064444c8bd517a609743e0cbdd077a2f945948659117e2f823d5c19513f91e5673a8d388f2739d44a4478f868a28ea371c343157d13de4378ce883eb1a0443d8629111a477c0fa826725020a4435141ab8152433c0d5840909ed0cde1a38ab683230cdc34081910dc5172e00c9080870b3a8c0d343238b762f7a0c8c3850b96192419b868110f6064419185538686374a191c5cb070a0c8c1c441918d02192443d89fd032206561a58a7c832319242ee802917b62f64340887b13fa0c8c8f384bf17ae14840ca8f4311821de40c8878e832b06542a98f028ee321ec4c945cb866e1a042e586e397aa13c61a18345155e13c451646698e7a2f922e5c385066e1a042e586e30cd21cf61a18345157e13c451d4669866e0e142e586e30d020d0c1a28669156613c45184669868a0d0c19b868108e21cf442a89cf015221ec3148669153e2ad2334c0190cd11cf6185864f08e20d14340873d0e551d5e10382de8e7b19641a286810bba21ec0148a371466159426788428e5721ec4f546e397ca00645ec847110f21a042ff8a7d069627f4054887b153e18a45ed86698fba03042a0927c8bff0c2c594865917c2386c18f906b1b9648d22e5c3370d022f741a18345156e28d4278c64f10f50e1619b84f1070909d62ee80a904e913c62ee84f0870b0cdc2ee838489e31a041a083450fca4cb450a438597761a043f2932d13250d8600c8e56866f0d842e1833686c30cdc1b08cad17a632ac1c28c350b72172c2388cb1197232cc2b18655196a13c42ef81d10eae) (q (ReplayFast.packedGroup 6 0xe4037834315822af413084bf044a046448e426186b214ca037c0390fca0c8402d8be317ce082c0374225829202a4869420b869a0e1a037c36f0fd246fc32c84f517c100e6079851b06421964092865f0e2e01bc1a08039097e089201cc12500720c7c622403986b20abc46b81250582489491587fd118a1fac2f7851f0f5a1cfc311872b08ea0b3c43292bf02d60e6c1d6833f0afa1e2c0f2826111821c9c01c820a8e570c7c61d46238a5e335a18fc31f1ef901be07983210cbe1c5c092865900b61eac25f92250e561fac5ec87ad08ea01bc95f83ad25e615f42bb8bdf040e158431182d90f760c7c1a747bba44a1fa439d865924561ff417185df0a3e08b449d88648f57049428d82259bbe124410382248e57016c3958703069d1cae87187fc8e2f39f43ed897e8cbf03cc46b81250a360c8432c805b17ce33e41a08c4901460eb40a98efe864303cc594834106862d0453187db126d054e1038e6481e703cc45b80f300b6054c2a9834315822af45318359064214ce46281da864312fc25b880c82a703cc02d8bdd17aa2f8c5948a7d17ce197c1a5836f13fa1fac76587bf0fc23a545e983ad219e10245f085e3214503ce190853300b60c8434f866902a61c5c1a28a3901e60d644628a368e2f2f745ea8e1b14521c5a1a8c5e322e50c860a9835117ca0d04623872b07120c8440b472b80b6340c5b583590cbe340467b8ccb1132423467e8e95100213d21a8c15300b61eac1a08351097e1cac85c87bb06b212dc3da8d388f770e2419089368e5712fc6668c491ffe133c1c4885f064238221a8c7bb13260d445ad8cc906b2231466343518ca61a0c32787e106a21cac43d8cb68e570d6491287eb1d2a1a0c32788c510f63ed21a8c18b0d061cac1a8499399ea2d8c1ac88c519e51eee02d8cf9199a28a444c8cba8f57016c5ea8ecb17ce2f8c3d5910f17c11eae5f3834f118a2f823b8c51525051a7e5f38345147919a63b88b28896f37e47dd4153a13a054a0d5c51d0355113628e83ad020206aa1a8cb5b14522d620a9c15300c103ce0798a2c82a7054c192805b06a20b7c08b83250a2e069c431825502bd054e02d834f06da205c271815322f90d3e1a7844d16810d4641a84df06da0d44226917c82a71714126825704a616148b69157202e44e413e81e301b6054a226c34f096e2eea1a8cb6d16d62d045948b5f16ba14bc1a8434f95f60d3c55c8b6c80b7016c2e1844c8653136c19491e68a671e3c5f2444d889a016c34f80b30d020a742a9444d8d3e0d1429980b30cd21f6c2264771868a27aa34fc69f13fa065429980b30e071f6c4a4469f80b602cc34ec681053919a6059864d00b6144c89d45338d0202cc02d829d00c1113602d80b3120a1934340851b024a1a3c2ea84e5029109b62a987aa80b7016c1a2834b04da29f221dc6070d45016e02d826d0aa627f2136d09d040908961d68efe840b016c03041fd840a07f490c4205839e15120fec69f0c0e033483240a3894236cc23c8477044a085401b406193261dc45dd405b80b64254030405b8166146c02d82050222028c0fe863708ea09b20fed1e30d0202cc326806100b6081409181250a36028c0d481190f760444226868f1f9a0f1421d803703fa14cc8f783870d3e17141518e2a8a671c0c35240a380c2016c04780a3070e2854030444d8d02146c326868f089606a42999083247611342a0853a8a6714f421b8864889b420c91d80cd0a82181c35343d7a10648ec135c5410d490816340851b0c9a1a3c102851b0c6e11d423c826b034d081628d92bf089a06b20a4c51b093a128c23b814880b7478c059820508ea016c08c8cb50cd2018434084e524ee14ca102c0b300b6044428d83d7040a09b60d4826ba10603fc35242058166048c34080610a361934347808f04da09ac36e8389049a08121ebc0b300b6046465a866900c20f5c28d868109ca14cc91c90d10a890f5e059866919723f3202dc0610166146c02d8637257e069c0d680a70f5e0f5c1c380330d3a1c0e432908280b732d434080610166146c326805b08ea4afc38181ac80b70184059851b197e069c1c3836521064314019805a997f19a40598cbf09ca124265fc0b30a3606b465cccb50d020184059864d0e07029c1eb92770e0532d605981250a3606b40598061024a1a0428d864d0d1e09b47324a3b90de217c1c3854106c622d2334c0b300c219a45178a3b1239300e601841c947702cc5178805868625223b4cea517b919a6793851b024a2f442b8ca15070d14ce28d864d093a126c091870307ad0e161d491610c0d01863f283850166146c3268681024a201434780610a6639f42b8851f034e03fc24e84a1097e0eb44a48341187a310c2a88769248115c6333883d0cd214d2299c3290ae10186092851b09ae14cc6ef849108ee018422283d6870b02cc3dc87e5070a02cc28d8125163e12743da84e48fab1f545f2482d9ff22ad202dc1190a361284479882d00b60f5a003c535000e1a92039c25500e50e161c287e48173190432280b8916f1b8c5f2469b819e03847194669838e069a1c2c0b30a361934340812511ae1a3c1c286690a7a150458f851b094238cc0d3844d00b6487491d466981661a9431c8db0870b02cc334853d0a82049428d8219070a0b5a334c0b3024a231c05988d7024a39f458f86690d36) (ReplayFast.packedGroup 6 0x151c2058b848e4f27745de8345142d0fce28982cb059f04940d342cb93b62f2c1a28a22817302e412e82190b6a0b2c1f9888d059d0fce4c983f321790b3e33982cf01e516be5fa834118d10b3e47e86750fd246fc2d782cf0cbf19d43f587ad0a8e48c485a89eb0682312a2d7c8fd0cea1fac14d8991133648c427ac1071ab90b2e05c825d11fa08642da867321ba36c412388d71bd20b2c01c84bf075a19dc3f491bf0b5e22fc167caf7154a0b3c27a87268b5f23f42da865f132216bc4dd465f985a0d0465140b984ba23f42da86730e56244405c84ad258a00e21f9c6730cbe24e47fe90c0817309742da8673007227fc2da872b043216e439485dd04ba244447e86750fe245cc2ef87eb0f7e151c1d6836d0c9e28841f9825b1ca6102403d8dfd0ee618dc05c47298b6a09743398729029227fe2658495129d276e1a483411419269e26589a68e53097447e86750fd61eb44ed89108b5f190c31c86750fe21aec3f58767076e184439484310bbe0f7404b8add0b5d276e8dd85b50e56097433989db216a05224edc9dd18b6276c5a149dd86920d044ff491192de0d2448840a58bba0292165c64505962772516c41d030d28a61b783510fe126261dc83b71311288610c935107e52826327806d209527ae1dc83b717d125962658964936f26dc5df835506822cb24eec889024d099623a853d0d2a2bac3524127856e049c13288c09217134c48549db8cb226d633a87f10d760f52167caa5059d00c619288c100611cae3958a8c935331cc4648c62904f29041a48c508e570d0439545358cda14f40c8817d0a690ace2f18b828457076c55182b3163500c64e580311c71085e0928de9257e08ac10b442f904e076a206c147081a11e42114197832e10ba4c9ccd91351260653684cf14cd25f62f18d9c92f727741a58a208a47148c63c45099dd614224a4c343068e2f2249dcc050a422fea49bc4ed19b92316096890d215522de5dc8bac9133317c633469f9c961a7a421c6551085217e1a58b1a8243048410f821110bd048616882d90242230242fce0711820b4a1bac0c301820dd41c348438cae19645c447ab8b7e00e236ec50b0f55085e10b86dc902b17746fd4803a4f242c216fc22105bd200653a834316751ff61eb817d0a7a14d2304c60906e91f6e33980388fab18fc0f447cf876a345a3ddd07316991eae320853d157518061b3860125451e5623c82128f2708fc7e64223a19a3882109c223042600da187c2b5023e0c3a3c7c5db10291e2e7148a448e7f1184067426b8cde0da4135420b87b6082a395c345143d1c9e1a08c228a1b142c3474509975235d20c3c4750a1a061c07885088e2f0d2450147138c9a1a0c23a86468e070eb4900469fa0fa34ca25bc367019d049e09384b6821b146423b86dd021a0f3425146798a9207242844669a426127232fc9ad098a2682311c343178115f60e780ce8af749e485945539d1e2b7a298c5310a670d1c1a08a8e8a632f341a18aa68a470d1c57644b7822600da0e5c1cb13b60d0c50444af8686308a172c2e5143d0af615e9120894324a41a3896a87b70d1c1a08a888417082c5e3433f840e2232172c34906962a82167cc9309ea3262105c3431541072e1a2834b151106565a0834714c5054e19584e6829300e45f28061213a1b8a030c7d50073018401c8149068a25243ed8194829303cc030803913fa24143ed855280730184079803902920d14105414993fa12341ed85528073054c0a480f30072072c1a2803901e601840a481530396082e1a58a7d07b625220e5c65900b628b451a89fd0f9e175c0e58a33242a1e2451591a70aa5072e22e87e11455054e079805b0d3d0526079866880c30184079c0f30072082c1678153097e072c7f681191cf6052431e92cc83972f6c25087db12f9054e0a992250fd246fc172833f06b212bc25b912903960f2473041cb86b248943f491bf22521fac1e4865319c615940e585fa896f489432987eb19d615942fd81cb09430d0c55a41cb88da146c09281cb09410cfe0a992250fd246fc5ed8be107922f6429191ab0b722f7a172c3c916c2194c5af85232411054e02d8be719f22db467f86590aca19e43f587ad0bf614c409281530af50b3e10580f30f2a00e4079820b067e14cc1678e7505c912be1ac92250fd246fc674912919be1a0c288884285cb1f3c02d82e50a220c82172c7cf244a1fa48df83210d0636b44be89b50c450b3e079820b0a660e1c1a682ce841703cc2be833f0a66082c17284bf096d0b9691287e90e76196451787fd12920abc172897f213a26044bd891d0aca12bc7ab462386862ac22bec0f3067e14cc3c98e75102e1f3c28f84e310bd14ce02d8be7213a14c61a18ac0867f03cc5948343213a298a190c7e70a4614bc668431f91ae2c7a123c12511ae2c7c21140f380b60d3c0798247063e0d0461e880318710c7e01c805b06da145c3f28dad0d063e9c03d42478072016c1b6834f01e6091c167cbdb10062f5a123c7e50a2e2f842eb8ec30c6618ec341807b0a6210248fd871317be47149a8824704e103ce02d8be706823122037c5d5265900e601c8be50f1e03cc01c8be506820d0c623806f157d098608f91da80df049418f4039807209b402d80390d3e0c84037834514723d542f18a3680df03cc01c870300c100e619080f300b6)))) (q (q (ReplayFast.packedGroup 6 0x76645c81d5867a193c0a48247237a1964051867309c608642eb82770b7e0cd435581d510b21fac14d83490fb64b145258107104d075619e8219014619cc27185d704ee0cd4355864f03d200e42df8c2b0d66096c0a48247237a1fcc3a987eb0f7e19643ed92c5136626e42b485cd0ba21154046855706fe07540ec9133201208c48a3433d82921964051867309c60ccc2df833d025a231485592c509250cf6051867309c6091c19985bf1e8a3d1c0a488cb0ce60ccc27183d3230619641a38579258a12820a4d1bd0fe21aec05181490072123c0a48247014608642df84ad0ce6138c2eb8277066a1aac8de87e9237e2394446833d197a33047e8831e867b0cf44cb431f80b633320a4c149040908b618f84d48293028c1238673066605248de87f10e62196432f85b5043a154c1a3822d15b5197e05191bd0fd61efc3d686590fb6265c32f878a8293028c12385bf10a6265c8de87eb0f7e19644a48659132e151c3398149068227aa4a6c34913dd252683585650a8e24e610383ad04e916461a38a66891f26644c6899c848f3fa405186750fd61eb42478b451682490c5a685b516822d1c7f486750fe21cc41238b4e891f028c7f486750fd61eb424785b50b221f6a3c4cc5d248631ca2c8c963248625aa247c0a3091e317463a8fe90cea1fac3d68c39248631cc2df8788891f028c7f486750fd248443f8873112c625b44af846f05bb15a403183e70b220b74247490398ca31a43308c3692031fa43f58c6901723252472c64f21851eae3f487eb18ca324405c8c748e530d241a089e687e70d1c1a489c8848f19842df8b528147028c123895e863f08741164247814608141f988430cea19cc18f87ab0fe21cc442186730fb6087412383330b1f23941168ce6863f1f6c10e8247267d028e10283f3108619d43f587ad0ce60c7c4b780a30b1e16fc394856912023e8c2f8869d12e924066398f2f216a233e103888d18991ca6421867515461ca4648458f87e6210c33a831f12de1fc4398858f0f1219844b84789929a31e22c7c3f3108619d43f88731040a0c7c4b786730146252448040a38a361fc439887eb0f5a235c09282190b1e028c12383ad24821e2218fc20507e6210c33a87f10d761cc43f587ad0ce6240c18f88cf0b7e24e42b48347132221242f8869d126526465738991067e3cba4c8cae7216a2b1249cc3471515233e33983f3108619d43f587ad0fe21cc435d820512060c7c49c8347119d25864a6852289e313c41c1494d8cea1fc435d898c927319cc1f988430cea1fac3d687f10e621aec1028903063e0d1c495431f863e049410c858f257e091c1d69241137224e433089bc927326346af491184e209dc35991e88b1f146c18f81250b1e41e2481c20507e6210c33a933f0fe21c7c1f9831f024a086495f8247075a26fc03891ad1ab9240654d8aa30cc22a9a467c92f0cc2248a2c7c5d7043209dc326851324be47c41b6926300f508b62b483830bc2096c2c7826f045a47a2036d221072a0584321806c91730fcc76c4899974a2e845d18661170d22260fd83a309351e266488c950cc231ca093c645024d1bd626787888133034c04c4247848e085e46b82168d0f143c37a460d8d0e183217bc05b19f1092e17b824a8ddb11dc44443eb84fa1bb20ddc0db07d505d60dd81748f8706f482d47b9807a1f0a24cc1b709310a1606e8e7e83e30a140f8417b9f0605ea1cacf830729198633088ce8cbf197c394867a8f1715949208f2f216a4b141d6820704ea2b0a38bc34112310fce2da871707e61c9e33d82050ce60524393820b0e530d1c3f587bf0f5a15949208f2f216a0eb4103827512c11c9e494867b0fd61efc3d6856524823cbc85a83ad040e247c13ac275214a433a38bc3f303b6197e1a3896e8b5f27344f082b313c914d65678a9714ca0acc56944f58f16133c2648a42892b017c6db43f3a13a099601c8265064a19cc2da821904ba1ed48e784ad09a20182167c4950e2e0b3a132c039064a19cc2da821904ba1ed48e782cb095a1cac0308225a58a187c7de40b38f72049458f907e807302cc4d185b507e625ac1f98039016616d412e822509ea19d43f587e90b5e099405c896284cb13d433a87eb0b6a19cc29a82648b5f097427a86750fd616d43398c5d0a6b48c407943f3816616d412e82250682254c1a084f50cea1fa43f583f309ca253405cc565017113961a0895687e70d044a74039816616d412e822509ea19d43f586730e5612b49188038844b19cc102812509ca08921ebcb27068a27a2167c4951781091e46b88b8817311bc8c090588167193c2dc80b9048e13dc05942478ce612fc102824721820d044a684c5129d08161028947068a240a102c34906822402059c25d09ea16e405c85b5040a0b3c33a87eb0fe21e4435d83d70e56145c1f985350166252c1a08c50816713d433a87eb053602cc1da810707c635421ebc4f50aca0f5a27ac6570cb23fa41a08b2e87af19d43f587f10f221aec1eb85170a6a0fcc3f0894b06822d0c63785fa87e7145c29a85af129a0d0444c851f1dcd0f5e39387e109590cf632f861f0cae19647de8b76859f250c32c86750fd60994059829b246213d4689426597e60d046334205843216e405c866d04ba16d4910826507ae0fcc167872b067a0812167c513059d0cf639383b7067a) (ReplayFast.packedGroup 6 0xa4639810d18c6196426286750fd60a6c4648101014e10b401c40298cb219dc3f587f1021a029c327819b042e1774014845d0fb64b14634835118d90436053819b00c600e426c811f0a26127425182610cb20eb423b846d023e19dc45f87eb113a287c63f8197079a043410a828e832f1e443b38c510816065c8e340a787a2018c32c86770fd61eb41728565058e08fc0538a98847f196411f8676858f0a6c32c82c71536232454c43d1833600e403183d0891f15942bb8fd90d690f4618586590cee1fac3d6851309b20b9445f90b5075a274424d85dd0c7a497a1e3c29b044e4b1c16c83ad0202122c256419b80c60b3c0cd82e700c619640bd8227235e19d43f5829b078e3b3c32184ad0e0605821e3d1af0cea1fac14d8101119212b216fc6431d9d05ee01c806d823e05ec7c1822700da3b3c88a83d11181066e32c82e7235e123c33a87eb0f5a0b7c3f8873103361f6c480866104ca1eaa16fc7891871066e031848f05ce19648d783c70cea1fa490887f10e621fac14d8493190a30fc4d48c63033605243ae82df1921124e33a87e90fd602e4256448f85ce121601c842f823e10b61928f7c878f19dc3f487eb1436287c05c8a1885cf018c411880885bf147c293925b19310b1e155834b0fbe3e54429423f8fd61eb4110c2c71e5d07ae1e388c0814f490c54a40a38a2e06b405388f3047e1364929849080c7018c01c86590cee1fac051812303d642e417382df0a2e06b409190b9012e1d9c32c85db11e608741108c39189a0ed42184221853611bc9008ded0ac208843ef42e78cb219dc3f5829b0e72040408b88c9122a30e454d83b5119e3a220f5c1230cb219dc3f8873118ba16fc2da89028247145c08c84d9034e2a4c87d40a38cb219dc3f587910f5a018c01c8123014607ac4798217a17210ba0f5c6590cee1fac3df829b0f5a04044d488c90aca490479783bd12723132051c03900c6196433b87eb0f5a1e4409187bf18c642e44a480a28247145c11f811909b2476c23681ad034e12440b583ad248231fc8e3844718a1018e0f58d250cb219d43f5829b00c631846388c3d020e313c464810111e5018e10b865903d6349433a87f30ea61fa439d87f10d76062c21680630b7e02a454f862508de0b9c44d8c790bca048c30840638072085c16f8062824718542f3855701ba048a031c65903d6349433a87f10d761fcc3a98217085a062c03186231535018e32c86750fd248443f887310fd60a6c2378063020e05242da8c5280c7196433a87f30ea61fc435d848f152a16c41558063188110b60c58c5d112e225461b85bf085a31a21cac2df0071085e32c81eb1a4a0e5410b86750fd610be14d842f18c631cc61f810718a110be14d87ad014608943e043958cb2349433a87eb18c231c4642846f0aca17ec5e242179a4a19d43f587bf129202a46318c7308de2a7a0f5d1af03d5049e09382d283d700e408c865903d6085c21785bf072a322c2f585e3191d10be28d911509090e5628d884b08c9085e61e8395190907ae28d864d007219cc0f585bf042e0f2c2ec8f0b0f2507ae01c842f023223cc32c86750fe61d4c3f587910a3604640f5839518e63e6464c41eb987230fc61a8c490a4e07ac7a58c3a885f146c08c842f222a212c10b8485879636fc3b042178cb219d43f987530fe21aec3f587670316123c10b8893189a224462b842d8bca1afc30886150aae14a424242178a36046432c8673035a025c218842d075a102c3c982171b7e2a742368c811eae171c2f5448f9116223c62285570c22154430a81b723da12162f39288885f196428d811900b60e5463986bf0d32147c63f81ad1b7e1ebc43243958cb219d43f587ad0a360464339856520d622fc85a8207075a1e4c6f48dbf08da11dc7ab8761152d0cf64a68b4481670d244f84039872a02cc01c834906790e5601c896512bd0dc64c584cb12ed0cf648484cb120902ce3398039097e12cc059881684430aac11041238aae48240db92848223048c0888a7285bb15a42fd42a98bae030c5418270848f0fcc4ec8a608463244c4ce422d885e1a5c5924221855e29ea106c4e310dd01be340806e83b3139c7a241d58d0236b20b8c2a100f5028e62590b5186d027e2eb8910807300e4272896e807305c40ec8039108619d43f887310fd61efc14d809f0146176c2df822103aa08b45c6820d171108b64a0810708de176c32785691092198403185f116e60aa45db8ecf005204044508b9c84432d945b4820d9fea096c1b8417183b200e442186750fe21cc43f5809f014605c442187db11324b140ea417184321eb4327867309c6175c488827704ae1aac106817116f242d442c8b6e841b2d9402d8b6322ea17c45b641d98ce60ccc39385b5043a176c48841d596b62ddc5bd8b9716fd05c6921893e829311bc32c82dc813f091c0a481d5013e00e40ec8205237a1fac14d83410f7e08840b885db0f1e09c4053825b072a0eb490084850c4217345fe85e11801027e0ea8149237a1fc43988659014619cc271833303b216d404f812d215608b4489409f814619cc2718247066607642da857503aa05248de821d0bb644d4118818b0ce60ccc8de87eb0536138c1a3833d084a02a48388045013e1b5c106433d8ce6138c1998f450cb2119428b91f10a6a041c4b08ae884631fc439886590b1d)) (q (ReplayFast.packedGroup 6 0x1fcc3a987f10e3e154434c851f0a4e2e4c5d98dbf24b60eb48d88baa81470aa4055886080db065405c806d0146005c19e80a70166195c13440a79fd208240538b46832b02e41ca80a28173005c12380b900da005c114867711e61fac080829b047d02e603680a30172005c123864b0bb622bc47e86770fd60a6c1128194847f08fc1a38a691192299a11fcb4511922d1a112c225068e29a4532810714cd08965a28b47020e2d0a036c0a30172005c01c812300d9085e14b86a284132d142628b468147028c10b8017007217fc15940a3802e028c5a683411669028e10b80a3002e00e411282090cae02cc7f442098cee22fc3f587ad04120b1c1a483bd13d9089610b803904ca15943ab91d0842f005c05182250f76091c10b82299fd20d1c7f94209968608245a242258f76065411284d10b222d12112c67b044a1fac5b787ad2169028e01c842f0072005c05c80a3048d07ae1148f83044e4b1c168811b03d502e611f8261002e00e405c8229022e0aca05cc23f04c2005c01c848501720b1c26782ca817302e4165cb4b06921ed44f942c7968a0d243da89ee817319ec3f487eb058e0b2c167834913ea27c432b80b8859f2d347f480b9168d0b2e0548eb70e2a187c10b8b86858f2d145bc8b770692195c10b89ee847f0b3c16f8261002e0b1c16583471fe608fa165c2e5168d08fe16583f3068e16fc11f42e594c22d141a5846f1d6e27a216fc039002e098416783cb0a3201b408c90cf222a36fc93042cf859e005c16384d303290b3e13080170cf61fac3df87ad0f7615949208f2f075a081c13a824684c3005c159828f072a0982165c2c71302133c1a38b44858f2d2c1a38a6c851f005c1478a6106862c9a036c06d048d0ace39483d684cb099442142618566005c13082c7069227cc4f689f50dea27ba163cb4b16862d3437a8b4484c3121413042b380721ed4130c261002e0a3e1a3834114bd0a0e293837a84c3005c5a18b4d16962d1c7f484c90a8e0edc5a04017802e09841654269898a029e91980a684c300e43da8261002e4cfa130c0170cb200e463b826111e6040408c86770d7a319a130c01718ee0984644803918aa09a432585db024622bc6338ca5098a48943f5829b020e310a134c01718aa31dc1308c890cb200e464980a318ce13143f04261802e098465188a51146062c32c84c90cea1fc43f986bb0ea6155c2a88611036e185429282812511098600b803918ee09842df8a2f1926319c694826908ba3152134c6590fc1098600b865900723224264867504c2315405483ed0e2a319a130c01719120984652869d18ce1bd42df8c9284c313242938fc0845b3d0c22683e28453089c2ee82d70452190c8084229844e3e0c16b828f0c8608a2115c2b70459085e33b87eb0f7e1eb410ac565117e24e4797417b953a0d2c50e41498bae4cba079c3431779018e5e18a9c8053176c3258740802f00e400b821700c600a425f81490f6a12b426282ce805300e40148017042e018c07985ff06920d0425684c5140503ce07984bf0cb2047c93883ad117e12fc21184790c8a18f431b92710c9e37043ed8215155a132c46e40f3897e19cc07988350293047c1e5927081e71964079869f0aca474410388bf075a19dc3f587bf04ea0d2427a40f3897e196433b87e9237e047c079927080c700e40148017042e05ec3da806d068209940318349029105ee00b82170cb200a433b87eb0f5a00e4130817b04560d241a08a01098a28fc1048a4a84c3085c00b8029007205ec1a4842f09e9085e10b801702f609a432c8260814f089c05341498cb219dc3f492110fe21cc450189fd0292282a134c72b0cb219dc3f487eb095a02e416742618cee1fac14d8227095a0b3c053c0a7240108b631c92811b4e1a8a115c11f2262191431e86370a26136450484a2842f121400b417b80721ed400bc17b002e00a401c8197042e066e0cd84c509a22ac210bc12306920c2c26589d4832f20b426984cb15c9018e5ea84cb17dd005e00b802900c6065c28a822b02f616fc10b422b8052005c031819702f616fc13485b50cb219dc3f491bf045a13c41154197832e196401486770fd60a6c130817b050627441a489d5020e273a141c34913a509860148017032e018c0bd85bf0a2e192c32c86770fd60a6c2ed91f10a6a09841598af11582041c571426195da098456f423f850613c42da823e85072c145768adf08de3ada130c107157908fe0868b00842f192c1a492e70b5d065e01480630072048c40d406382f600a40318659068214cc0868a8680c716fc00bc02900c6065c1a3801715ce131456c40178cb219dc3f587bf0f5a159445f91d11cba0eb40268207033613141418ac504ea005a0cdcad509962aba0cbc0630052065c0bd88570cb219dc3f587bf0aca151c8358e5d009a005e32c86770fd60a6c3f4834910a620dc00b89d4832f065c105401788de0ecc46480170d69065e0318659005219dc3f5834720d6081c2a383ad0f7e15943d682750f1615e2079c3ad117e03ca051c119014505ee1a38028821b1dec37d40f381e63f2c6ab40f3899603ca031c063103600a2079cce91fa20bda031c0290072196433b87eb0682046447987ad0ce60d1c1ed80f3216a29fa014c06300520b9c0bd80390cb219dc3f590b9064a0f1a053c8c9075a040416f81608053) (q (ReplayFast.packedGroup 6 0xac018851d064e479c093866705b20b4c12a82b9089a13840fe87f90296057a018c03103aa017409581950cd60ad4193830502a223ea02ec03103aa044c051805d0329044e0ca866b056a0c9c089811f03d630ca0eac19506b600c2051c0a3032a0c9c018866b056a479c0ea820509c2054484c4205832a0c9c15a85c10c9e0ca418081eb84920c420eac35b0329028e0ca83270062493c26b9171014500c60ca832700560c8c34085c323ce199c0ea81eb09c207f434387c70422081408d8030842306542e0864f0422087c65685731182191a102ce85032907f60fe838483d70c8c340877100550756191802b0d021464941405d8cd60c9c095805c832b09a4217802a806b3ee4244402b840a00ac01a82050d02097410c882f0f6a191431c82b7078a085c12c4187849230ca095c249256900d6102803500570974015405d80560ad402e83048147028c1884125885a3962051c66b056a017482a4035806a0814051914305ad028e01a82430236081410c882f03d6028c2e2403584ba04943408205213a193c12182690b86479c333812b09c211d45168187006a0e9c10b82cd078a0962095c53d1965049609282d7213a0c941f941258d0208143278225032a049433381d5056a0c0411d824902560b520eac1250cce08148f385c3213a08aa095c12b07b104961928195044a427412181010249065628981d5040a06542e28225840a0894186c6810a260ec216bc5c308c9090e1028f7c8457156c659419589ae479a092c1250329085e121867d042d08161868323040a08ac12982d703aa175c0d1827685af0c9c2e2830d040a08ac191868108061e3a115c20504a608ac19385c5040a0d7c3c7422b8bae108a102c253061a0c8c1028c2b04560b5a102d09d061a0c8c12982d70c720ae410284650a2e11363fe81a686d70dac21d4269864a42741344195992e430464f8c59032a31aa192d09d04ba005a102d09d064a0812201c1a307610f6e22e8834860319bc3408301241e24f21ecc573150100be01783d922450f4622e84de821b04344bf433da1be2cca191d09d00560c9c00b832507e50b463e782f684d309a41a08345144d09a65088349179d04961a08349142104866fe855b086e140a07ac44704ed027e4e189c50bc6271a039c979064625fa016d0f511ed00ae10c802b013e193c01687d505a101867ee83db223900b6015809f0a2e0184090802d0036023c4cf40619efa018403985c101ea00ac08b812508f60fdc341882f043210bc31c83d3078a09a412c80cb15b903d67be882f013e00ac03980610c7e03d41e884450c86191419e43d180e600ac3218645024a170403083d307a101ce03086050056427401c836d08050186015809f00c2145c08b807321d101867be802b0b7616d484e812502020db4271881700c211348be409f8056122c2dc809e89171194217802a844f089c6418d36885f086444643ab8c6e18d41d542698c8a09a204fc2190f6a027a1f6c5990b890f36061860a867726ac19d835921c22f0214bcd71052e35b2113cd4d11aa35220f5c219105e18e431f864503d500ae417802b0b86124c1f683cd091617743fa8031043210bc31f92830c8619142218226892716ec015448b87da086401585c308ca10be26e86708767352c2f18d4e805700ac417863f0ee220bc31c863f0c8a3df410c864f084610bc1af83b2885f030c409442386be09da015c3ed0432473c41782b7213a0db41e6842f0056122c84e84228917005c26f88350a8604748cd4485814a11aa226caa516aa26dc22683b909161dfc3a3871b0fe619d430e8576885f0fb410c882f079a028c232442d885a10bc69e444d96aa13444db43cd843e3c22015c3cd0d0e00ac4e5442f876a0ee468a442d876e0ee46844423802e2d5220fc6830a19100e5aa870122fd0fce4b9834112b50fb684e820487a30fdc1e843db87fa447a1ebce4912bd0f1632783c5066a030c1d943d1883e0eaa1e6c6870a1e031401b43cba68635ea1e3c5e112f90c0e7a18a4e823b32a4181811d0a4235ca1e2c7fb010a014416c43b3840209ba1cac59f04b10dee3408387058f0b1c150412791ae049c43b4235a55e08d413e917686a3166c12c433d87ee10dc1d5432188860f4a173d16522c60ff4800423f9a5208fa0f5c5db03d504ae019802102550b963ec846885bf1cd43ec846a859f009c2af42cb8ad217843db41eb85b2046c32781eb0f1e09c405580c304010b1e14c860885770c843f38b9119dd0ace2f1920a824f125c1e281268553078c1f583ee854717646fd42978bc617846b3428f8a4e4632134c64307550646285819084cb170402d42618bc2295a123c6070d41017616882d300ba47aa11fccfd1a8e130c6b5422987724114466422788ca0fdc21a83aa844b4b1c113849505b108268278df11d3906562b18b1c82470f9c201410d8996269205cc26b0a1614f4374841d032202ce0198180814f0a8c15d406f8cae3f0a036c05b1581005e0368017225a00e601c806f0bfe0a3a037c06d002e2dc40378943176600e45c5812316fa131491287eb0536041c5b3406f802e01b40378baf17362d445c5865709920432037c06d002e2e2c32b8b9b099219d43f5829b0fe62d9c0538b7d020e237c5b88bb300de2ec2053c06d002e2e2c5b38b9b0072046432b84c90cea) (ReplayFast.packedGroup 6 0x22e0458dc2880703a427687c287e70cc48c843eb87d60fca197c21d065d0fce0158ab087d70d0c5eb433384d62c3406742e985d20cca1f1c0e710750f66035808d08a24bba1e5c27d11d50e9e1d385091ac50dee325837a878b04649674013a5524a3425a84570026238a1d3c50907950e5e21a8e7885ef0e9c20e41ff80b60bdc0ff8cba8723030c233437b8bb2472a1bad06f1f3a0ff4836436180ca01ac807435f88b611648c6435ba4ca12ca1a7c27d069d0d5e4c389c107ce26b21a7c3eb11d50c1631b8304869b453422b9152868b08c411784d4867b086c137432f911a007a18fc31f120e2a42195c5210d81052e1f3814a865319ac2e94241848232b212ec25d16061e5496c43278a4e15444388d40864b17a46d14323a39243120a0c6e102823aca18fc34106862aa2188c9ad130e268427989c0860b1904322893c86070edc2038b148603130c80e42f188de130c7de42e593c62a441a58a1085ab0b544c642e38a4e1b9216ec6b71692113a16ac2b10cc10b4e2d687d6853f301c0ed410b84d619bc085429d8c7e18c443d427186d21cfa017c2551119006e00d802e8433024c14f4097812e09c2101c11f096507f600b811f805600e615a8039023e19342ee81fd040608620fec0a910c24b3494981fc84330ad401c846b23be2234061928e84070dec861411f856a00e428e85dd015239d408f41fd84a60e0208fceef04ed01b610c8f728073080c036811f056a39d425f80ed0aea0a7401c84d300b500e62ba81fd0cee1fac25f8039182507f616981fc8073432c15a851b0f5a00e432c8677091e1fa214ec2b51cea12fc0768994823f01b425f8203056a065c076cf27147501b603680ed1cea0d0c4a540ed840601b433d87eb0f5a15d473a834300b642d44ab406d840619ec3f587ad056a0a740ed85651e5e49040368a650cb201343b6842b0fd21cec3f58a7f055e17ec1c88387069a047c17180ed0e1d01b6101867b0fd61eb40ed86910aea42d4036429d8cf61fac73a891f1f522482101c203070e48dc1724203853a0ad410183870bae28541c4825322490a7615a82d5070e0a7416cc2a10b721e0a16ac2d5056a0e2473a837504a60e1c28b91d3220a1e8481042d586ea119a0c3c3b9030d0ad601582b510390b4e485805a859b00ac0e542c79f0e2ad215fc5631fa90ae64c78997076a25fa039c98900e50ade6cb8ab6856b39d40158211040909a6071846884cf12743348357093507fe2ba81fe84bb11dc363424381220d8211dc0651c19032604880c884571974197422583620bc210fd24125e636a2059c0b3083908661fe8f6681e306a40d680f12105085e1a18bf084230d2c419420591fe0d1448c41ff877a0edc18f4171857e0e9a00fc5b5003d031e2f18d18803f16fc23280c70a2e007c34083b0803f16fc00f802b11de00ac00f8531081e19dc3f886bb003e00ac1ea8f1282c3145c1d8411386822a5a088c9ad0996261a063c01f03a9025e9a88258803f4994063802b0c96007c04b851b0b7e176c8f88113176220040888343167e045e6fa83d4822304440ff41138b7e05c2088c9df14d9025e00f80c70056085c2df8029100216d408b834302262cda02ec25b070500e61a18b32803f031c015864b0cb2085c2ed80390422007c28d85bf23e219dc3f587670b6a1c4413b8f7504b6025c08883ad00ba05841c1843115960d0c5f5416183b610c41a18bec80bb196433b87e9237e01740b08343164a301c7aa4161984e302c60a8c310be24b5202ec1db068630b200fc211018e00e42ed82170cb200ac2da87110b7e09dc12d8097003e1f4c33b87eb0f7e081402e81610ac208641c187330ba2087c2058d808433076c69a83431eae2fcc2388c0880bb16d41d687eb05361d9c112805c840b196438885db003e1f4c33b87eb0b6a00ac6958219068608140ed401f84ce007c2b64225870610c410fc7f10d760f5468e405d9a6a10c402e8d06843330c460588f51829066e0cd90b8842f16fc06385170c96176c45782110ad61a3c163807a842300a406341118a3605840888396840b2b7c57c8a8f162e11c416e41ff904226d453c411794ea299453881db022e29aa0fec6550cb22e62063c5bf08ca07f40ea85db04ee0b842da87110d6616fc12c832b0056192c20f80c70462264c40186750fd60a6c0ff834b0606291a0ffcadf1e862be2063c02b03aa176c13b87110b6a0b8435981fd04b20cac12d867303fe42f41c180c706961232063c0c715b507fe01585b503aa1c4412d85db04ee0b843598259065607f4325841f0cf61fac14d81ff03b60e0c26a8adb1e862bd20ffc343069620941c18a0a83fb16fc23281718b6a176c32587c5083e376c2b5860502e107ae697898283370d1c0cd41df84fe0df40ef41d786760d3c1f388b683ab00ac40e419583ae30d20c3c4d107c5052e1da91e482570da425b410b8ab6172c1b386a4806f042c08d803682272cc4595833d02262ce208bc569022d049e1b189f6823f196415781fe822f17842058eb2821f043c4a841138816159a087c4c9129d028e1b2818080bb0f8c68640318a3a1d82015c02b0b76427419282690f6a0fca015c195064e00c401582b50cd61aa44638311021e061a015c02b0062065419383230b86479c093838500ba045c2ad84e080bb42740ca83230b86))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0a028c00320be00dc00c8ee11dc6111c023c1e908d1000e0018ff1008e452c01b8ee11dc601448a884971bfa11142bf83d280a3062c5a4914d07fe21cc3628c250131000e023914b026e046400181fb2299000e023914b095a43540c580370a9a014488685a30e164ae40d9801907324544255813b00061f2a053d15505024502023c04700a303548864047806e014486a80470316153488681b30f9501460289151008e00dc28b818b0a9a00647708ee301de05449ad9153221a06dc0ee8709184a026c2128fae80a30eb401b85171dc23b8c25f818f21aa029c05b8ff100a205342068305093502de87f80370a9a100443986c90de61ef488640a7831e4354077818b038a4434053914d07f60e3405b8427229e03fc7f8841711f2454a07fc14d221502de023811b0b523fc42408050814f4434048818f21aa03bc023818b006e15347708ee3016e109404d86d50de607740db81b522a645245498c2f04960bf408a9049074a03fc05340b7a21a0244023818b006e153400c81a101361b3c36a87550de6077405b81b7036a454c8a492970f4221448a78f8f027d063e0c784ab229a00dc023818b0a9a078404d81950da9063e01b8047031606743ad86d5031e026c8a681e1884a06862138f63229d06760c580370a9a065637985a32219063e1c683fb008e15341f480b7025f1f2c886411b90e6034c6eb40c584f2033a028c0ef00a205340974037a21a0064262879f09ca12dc0d080c5006e427c26a80c98b6e0fda062c4b722960064212835d09d6417a01bc4c50342063c84e80c502a2435427283eb00321e7c7f880d9096e452c0648037195e065451540c980b615d42d992f507ee0e348a640c587ae241201bc4b7229600dc1c6819c806f063c25084c509c2046c00c879f1fe212dc8a5804101b201e436286ef0d861d540d084bf02020efc23784870ef2484401b914d0d6e453c06290ff0192078415d84530bf907868a68ee11dc6454c1fb86930b2903163aa92a90dbe0fd4332918e806f128426284e100321e7c7f884b72296010406c80790d861d540c784e50026454c47084e90a1e22c4062914f0466106487f8037011203ac0f0823a831f068400c84c50f3e3fc406c84b72296010427284a1026204b40a890d5036647bc8a6909f071a01e41f586c30d8a12d405d87550dde454c2338425078215d402d854911c2072427490ff24aa22c40c7914f034710e482f41a1898a0bb47f880d90342068c24e41a1834212dc8a584c505da3fc4020818b09ca006482f8f3f09d6026c369924b10e6427c26a85b708ce173c28e844e83433b8477181a117f21352275c019084a109c88883911956453a272c4c50942137a26ac01908d512de25b84c58942454441a8019258512de25b8445088611fa25bc4a109be0f4c2de84648733056c05f41fb80be1f341cc85b503f506768a6838f0339128625084b18032119a256c14d026d128628c849d80323b847718c1888ff3b84771868e880f03bc203439d8032481c84b801921fe06343fd8335225e417c8a087b11c024522097c02b025d07e6128915483ef43fc274886321a9067635b914e813b06c40d990ff0d62435201dc15521a9006607080e320be3fc46e3801922aa038c7f8910d01c2417c8a080d101861b0c3628c25033a01fc8a881f7212e07e401d86190b32181a01dcff100ca00ec043909f069a125c1429149073a44bc04e8189084a062c0c791ff1e0e43fa1cecd65086907e67f8807f22a200ec2ad86191aca119203fc40107fe452c03f914c833b00648aa910d033a06dc0da91530b4a45220cec0e120be038c7f8801922aa323436486f3221a109430c84650a9a06743cb41f78d8a02f661287748033038c7f880e120be00ec068801903f2427c03c81f9229a11640fb915322820a040718ff100ca038482f8087221a034436180bd0ec606c487f41f983ee454c00c914b22820a040718ff100ca038482f803b221a1adc8a78455084e4c4c87f80bd1b8d07de8a0828101c63fc4070905f0076021c88680d108b606dc93f40bd8d8a309436180192296450414080e31fe20194070905f0076021c88680d1017a0a143b191490366435407b84b1084e453c0e9c50110c502f606080c3017a116422a914d229e4a5c28085cb23e500668a0828101c63fc403280e120be00ec043910d01a23b847718b49229a116424e915107fe1dac36186c50d960a143b18c250e6e45240db81b10366454c87f90d5003244bc0e981888033038c00c81692215006607b80e3018202f4275824b05fa2ab41ce81f903ee006427f847e893b2d248a6845922820a040718ff101c2417c01d808701a249fc88680c1036e06c40d9915321fe43540c2910b09f205445e88e20828315940a0449583ba4a1c11b42a18b76170c19686050541124e10e801e891b22343b291de80f708742ed827700f6176c3258dce889b21e42fa8acc86f70dec03dc5db0c7a1a04319863b0c7e1a0c2da85bf043a181422682a100f64a9c13b429d8bb6192c28e80a910f6475c14e80950c76183410e844c891730a41a1802b1631086e73a82771daa086a244c0d912cd113632585830d0a191a21ac58107a510c64fc8105170110be29e85150c5e18a42828e410d4a071c14c85ca8857149c96888d08847140420d440f8daa1dd2203c4971f9d) (ReplayFast.packedGroup 6 0x62c8aa8f8f04f20a1c1318011060d013e04491530026453c027914d08a201ac0468003212e00647708ee30ab6119c23584250136427c04e86192282455406e828126b2309435c885920bd026e8a9855b096d02268a98003212e0064044809b1fe200f406c80790d8a30942ad8467084a111c09f409b8032022405f815521aa004c8a7804f229a114400190970ab6119c212844720be03540cc80c9013605ac0d2883881130224049c0dd22810226009914f009e453422883932296156c04487090de21b140019097009601ac046801900f23fc404e935904f2024c86a80e7027202c404780cf0afa07248a490ff06a6491a058c0190006425c8a5804b0026453c027914d08a20e4c2ad80890d8a01e47f8806b011a02749ac827901264354233846b0baa109482f844f0332032428e88390135024e0e6815524d1022637793090006425c0258013229e0064233842508220f04274857500b6150a027c0190006013a02ac6790a85013e2ad846708d647bc1fb81950a1e1fdc021c5b709bd004e35b805520be443400190970332013c8a5804b0086004c21280931fe2427c08d408580ce019440c90d502aa3fc202ac0b100a901de1ce90d480ab443402180191dc2004c1d091fd01de032a027c0430d6e064a021c0030086417c03b804f010a01548a5843d02e90156069818b010a0e8402a90ff0112454c0de8003212e03a4021905f22a221f437380bb02ee13a484240d38086417c03b804f0032034a042c04320be01dc0278019010a034e21c80aa810b02248a99151229a01dc001909700aa43fc074818b010a063a03bc08922a610247f8807701b24432044c0890086068a058c441087e11fa044c003212e3f848a5805521fe010c82f915101120084027841b1fe213a420088d9221902267f0914b0086417c00c80ab03164434001909722a2015487f80e910fa1bac04481cd01fd0156021905f003210e402a818b0156008420e40558086417c02a915308724544886841d0a9e000c84b838b07360e848a5914d09060fec25380b080ab10e428081c9084600cc91d4043a2a2000c84b8043221a03540cc805522a6034c87f850123b2452c24181d321aa3f8c2a6823281a7443402a91530006425c0cc915101fe073404486eb02750226385808880ab10240698003212e010c8a880191dc203540db81990a9e35540ee842500aa1c2c8a592e910d206748a640d39fe2034c03b419d874247f423480ef88ce4c0420f4077a29e454400190971fe200f403b86c3251a06748a5886901dd06760ce801902b106767f8819d225e183c30c914122aa036c14092e125b9067600c8ee11dc616040d0861b033a1a3a0d0c01908d2000c84b8425088e417c0d08199221906860698003212e00f487e419f969245320cec44308ce144c1e94175873621048fe409b80ce000c84b80430032026c989817504f215f48a4419587ee0a9c2a241938866004c886418587ca384a064c003212e066402190d501ce06cc0a681850dd604242408193084a1ae40f386cf0a9a13043aa915109be3fdc458914d01921b6a0c9d0d5029a06cc00190970326452c21381e70a9a12c20c9d0d5000604dc5a48163229a465c8c441858006425c0cc80d500321b4c38586b90b4610940c9414d8006425c8b4859d081d024e2128409086610e40a6914b20be1b4c36a8c25010e035437592b90de6061487f86b70125061606a8003212e06640ca84bf01d21ef4112878709023f6c0dc90d502aa1382049c093039214040c240b7a2d24352049d14d00d6000c84b801922a60d340db805726b2442413c90d5038a32aa009d14d00323b84771809300263fc48cb846908ce454c05b812fa0be01d60f482e08027024c8a68003212e01d406c812f0d861b24379819d0316066482f91930a6e140484f91530026388486a419d8032119c0cac54d0ab607740db9152825f000c38690968127000c84b90ff01d206340d880931fe200f406c81950e161c24925929500f205dc097909e832b024c7f880d90006425c87f81b1031a00640ee81938a9a119a049d0ff000600648cb846722a61574049905f009e069c055413b8006425c0c680e922a204ec43e8ff1031f01548a5414d8006425c2128439027f1ae482f4089a282000c84b80e903621bfc0bb84e9003232ac09f9155011247ec8a64089836202240358459004904fe14c914101d6452202ac39b00aa22aa09dc003212e036420a914b169247648a684e907fe236207fc1b10006425c07490d501fe3fc406c87b9082a1bfc8a58177025f13a48ec40ff800612fc0b190d5212e03a409b914b10fa1b9c954929d01df1adc8a640eb81ba161a05bc54d221a021c22b806b0006425c00c81b701aa06644b381dd04f21c2c65592b9038a435425a91088127000c84b80430a9a06f40c9812e810b21a4392887c80af12d401d910b21a9014600c809310a2454c0019097221a1e8406e81b721fe063427681dd243e219a01dc4a7096a00ec8a8404782aa35fa01bc0410ed5000e15a80512296000c82f910d033e43fc0d880370a2e062c2a680191dc23b8c0238ff1008203640ee870b249601e42008bf922a211a42258dfc808f000c82f819f21fe015c0c5803700323b8477182ed22a202140a690d5008e03ac2a68ee11dc610e4225914f23c2454c27684a908a6)) (q (ReplayFast.packedGroup 6 0x148495c800d009e45a4032914d21aa3fc40e28046803b010c01b8051007a00240db8013229e000c84b8021229a024c1ec803b2572007484f403b80a2000c84b803d2296012c00481b70026453c04983d925d2492c01d401180220144009914f007a452c1c78003212e012c0048453036e01d482f8021229a024c1ec804f25d2492c9848411076a00ee03c91a100763fc2010c0191dc23b8c0104075871e109c35c8f25082100868f780211026373c4098467218602aa027c0510026453c0048453036e0234035809326b1010e0088013229e00f48a5838f0012000c84b90ff09da219c382816d07ea109421383b520be23647f882e11b1612c2008c003212e00f48a5804b0012004c8a7801121fe03a40c684ed00ea0422008c0930006425c009914f001206dc01e914b0022153402b905f006e010c86a839f009d015e21381e6809f00dc2ae854d00a2000c84b803d2296012c009914f0012114c0db851f011a3fc4032848925de062c9258e1300f2140c84f847b23dd010e01b80110aba15340288003212e00f48a5804b0026453c0048453036e02340738fe31cde062c25a914d23de00cc1d185a080230064008846a803b0e7c02b80b6802300440e2911121aa024c001909701ce019c21280510026453c01e914b071e002422981b70a3e02347379359096a4c248a6841123de0fdc290852f0dda496c69d4011806e01440019097007a452c0258013229e002422981b7011a013c0088093003a3fc403292ef249601e484f804307ed007600e905f0c1e00dc0288013229e002422981b7011a0e7c86a806711d2450200ec03700a200f48a58013229e002422981b7011a000c84b80d50332109c042808a8023452c009914f0006425c00c8dbf0da2060c05a801d01ca02ac008404f807a000c02790c5257d013e01b80191dc6119c7e984de806f0144009914f007a452c0048453036e0234001909700323b847719151006e3fc403b90ff012201fc274804f038a033c04483910db621640c24089a2a200f48a58013229e000c84b800900ee43fc0468453036e014401b8ff1009e071407b807f09d2384c00c8ee11dc64b245fc90cf08d101fe8a88003212e004c8a78009007a452c03b90ff011a114c0db8051006e3fc41c780191dc23b8c027808909321e64984807e8113071428f80131dc23b8c2538a93229a47bc1fb83a31cd2088c6bb407f882210942138467025e11a203bc0e9031a13b443e80758bee219a01dc0090006015c25a803b00ed01468a080750026453c00c827f04f60a048a4913f22aa01442a6846a80eb1864053403d807a43540019097001201fc8b492b90e1601d404480af0b46153400c814d20be111c2334089801200f486a807f0006425c0738013229e114c04686fd228101fe25a819e807b01fc7f8808921fe071404880d90006425c01e8013229e002422981b7011a0064062927e81133fc400190970026453c49b800880ff01d4009914f0012114c0019097026e05548a8854f00fe022420190fe811302440cf8009026e05548a8854f00ea004c8a78453036e023400c806b228203740ef896722920a046c1915480ff129c0cf40758006425c0c581990a6e417a004c013229e0024228914d08aa07e2027c003212e45442418013229e43540b180e7066a004604d905e801300248aa804f22a2022403f8ff1012600448a481b522a6004c8a7808d0006006404e914b026e058c0e68b490bea4534144806b00e902760049155009e454404483fb04a24532044c0112292024c04e808904fe450204ec04f00d645348a88003212e2d248f7914b093e120c4564089802245240da8013229e023403ad29f0e6e05bc8a0400980ea417c001909701aa00248a5801122920a340da8013229e02345a4914d00d602f49ac40758012452c8a980191dc23b8c223881323c2119a004c01122920a340da804f22a2004c8a7808d0006425c1d68483006e3fc403a8067001201ac86a914d0136417c044809d084a0b8424888ac813b004c8a7838f0006425c02583bf0e961d443aa817308220424274818b031a384c87f4089875a022204dc4270a7101d6009914f011a013c8a88011229206d414683ad0006425c03a83fb229a022482f80d5084e022e45e935881134524027915122a6000c2ac84a322820e041fb837d0b7631ea03ac04f22a200448a480930026453c04681b5051a00dc7f8838f0006425c241804b25de391c3a78707077e1094213905f05c2062c0759140806f019420080d9248a00da008c04f22a2454c009914f0006425c00c81cf10f244fc008914b0096120c1c780751fe2019420080d9006e1b0c362924b0eaa1bbc1df842720be023c428915501161d640d881b303ed01d60019097009e4544008914b0906454c009914f003201d48aa80df10a2417c04884270a7203a487f40758022454c0e7801910f2004c8a7913f0b92452c001909700323b84771914104aa44bc0f28d590f1a1cb482f816d000a1094233807508d100468a980111fe2073c00c8879227e09548979141011216948aa408981ba0794009914f0006425c00c85c90fde1e3430783f920bd0046027915100220ffc0cf401181b2000c84b803d22a61dac3628c25002238d482f40118d8a49ac36187230006425c01e81cf003221e489f8013229e023c29b88510afa) (q (ReplayFast.packedGroup 6 0x26601584b2812b02344ae836f12b502364ad802b011a254c2598093a4ee047a046c95b005600dc197821080f314542ee808d012601e415089b080f3024c2dd803b06da0c6c03c40938c9213da046c32d011901e6194831100f225541a0896c80f301e40b3408d858212ca01dc8050075021e581801e80f706d4075405781f2015a03bc51b078901d6461825c80e300e4591406183c608d202ec03f24fd014610e807b003d011e0238c3f213a1da2023c02b066d010e1a180088067011c58388f100662c142df8aff023e16e402140478066170c582403383b623c40288033160e0c5c8d98b090bc6017457f8565008e0b1c563404791e201440198b07062e46cc584805d008e2bfa019c05d15fe0144478867300661774514806080bb16d458087110b82096c1c18b0680a3014457f8071160e16d4388805d160101c602885c115fd0146536860f11e2047c583864915ca199402884650a321fb4584800906b20aca028cae5001a0bc455a401385361e440094043960200244158fa1040e19cc446803380662b1c021876f1602419c0284043958e2c1c584865320ce010a019cb0715ca195c01981da80c349dc5844033960a00cc2ef85e303a22c22028c071160d00ce408867680330c8c0d340098032305c004802b150e0d2c1978a06801300ac54380090056304400c8c1724ca00ca00cd0950031011e023883080672a1c08f800880332f140158347150d00261a38bc4800f001c015853d011a002403a8016801300cc0158007011a34fa003c019001219b440f886f011a14f40288061021610e40034061801200644a286030a7a14ec40f8191038e1a6a028c0090a7a2514301881f0a76142c28381c70d36006600485b50032142c29e80090a7619b4046805115d6141a028c009003219b434180510c5e19141cb82f680a3002429e853b0cda02345758694803300244a286030a7a21bc92d8585103e142c2a682db04d60ccc06885cb01c602e402d818b00a20f4c03b815d02a2045404385030d6e0184173823d0032439413e81b70929021e12084fa80ef00cc10640518a7a00244a2860304d6207c2e580b90316016c36e833301c2038c43780d105b600cc015853b0cda1614046864d08ea136443284970e26014435b82e905ea018400c82e706ea439413e8087036e08dc3d4871908ae309404c900e806716ec004c81f0a7a002441e91610066118c06781c7012500ce004853d070900260198009019a181c285800908ba024c0be80a70c5201da004c033103e2154019850b012a026c29e80a3001218dc33785030d2a2a4c2e2809d04aa038c1348159086e160a04ec4bd02be094c04e40a38c6a002204ec0cb04dd025604d886f0a7a138c4328ef91b7d00ce29e86a7013600cc0bf80fd0a7a390431b850b0a0618a421c809c806714f4353808d1c8218dc34a81c703da0604019850b0a7a18dc281862910de1a0c090809526022ffa04dc86f0a161a0c04d845d001218dc3148120801300243038e408137026c05180a70321028e437853d0a1618dc281802b01461072053c53d0d4a002472081c70486181a051c12909b204c204dc86f0a161a0c04d86370c52048404e863705e6207c42a8bff0c0d0276046850b0d06349c7d7409b801214f4352809b038e090c123409b801214f4123809388ba0642046c08d103e026c049408d8d06142c1d887dd23c6142c29e809d0a06207c046817d070e0d8c91c869b026642742e586dd02fe1a0c60186890c9a086a04ec0ed103e02340be838706c61a6c1c4815d08ea294204dc50b085e1fb2049c50b0a7a02340498503083a00cc0c080c10ae1024e31b847d01461a92046c53d0a161a54283847b239a1072045c5e308550226763801e810b0d0c01d407f868e00ee0158037803a24a403d8029805224a400ec01d004100a6249807e804300a401b8933010a24bc010892712463fbc19340218052247401d8085125e24cc26b8021125216ec49580890c6e1dcc49183ad0f910226014803b09ae486c25940798bd20afc037c2b10c21008601d8029010a24bc0108932805324744998085125e24c401489290b6a24ac49185e900de076a01dc933124200ec48f808912520ef4042892f045e01e449540898b8224c4249803b811224c4014803a8113248c490891d216e170449483b90112422c3d94089923a170449489212486076a042c5bf125200a42e1893080ff17044984079805216ec498402189ae00842d9892a8043248c32e85131e1e239a00ec0291262008400e402986b6080a010c91d006e199c010891f076e2c5490d87b3097e1d0c8d68922804300a42c286670c921a040108815124e08244904021804213dc48f40298b8624ba010c92b03b600842f08eb31f0e102c49489250052081203bc53d032201dc0e386a70c2e47c203bc0b31c0901d691c881c80af0bac0a340518d021a941258646809f0aac180404b82a2101a023c5e3028100e602384930071011e423829d0071010e45f81da80732c3c01c92650a6100e601c8530807b180413892a2807701ec49440378b7624aa010c5650ad224a42da892a803b1c5c48d401388e208b2008d18520290036015821715ad002629e8e4105321a92001d10d006e014401e914b001206dc009914f0006425c0218011003a417c06a84270d72015c36986cf184a) (ReplayFast.packedGroup 6 0x122c348800d015600e404983031a1d00e6333866d091602ac2b18575001a00e41558090815700e433380ab06863082055c0310285003601c80310cce3edc336848b005219440068d110156158c0a18d8e81570aac8838f5c8063199c01c866d091600a43378651015603b40678031001a363c6c982f119d9033e7db8d2d171e354c1558f9f0c4e3d743bc874d075a121c080810503562932018c6670cda122c05580ed007219bc0678031055a2cf2018c6670cda122c05580ed019e19bc5c08b950a423edc01c80290ca21f7c3138f5d1bca1e143a383ad081212e445083dd08620eac01840ed8ac615a46d040cf80720aac05586671f6e19b424590690e8e033c3f18d31119a35e2067c05b0157199c7db80390cda122c014866f0ca218d434885d909be02ac66583eb19fa024c5b58ced0ad2148415590691eba1d1c3a48085075a228425d8583020204d412a825302c902ae33380390cda122c014866f0ca202ac2df80ce81573edc0558d5b173e364c1f382ab059502ae7db80ed171e35ac15580aa81db0b546a3832b1b09033e6d78d95176a35bc6c4856905561f8a048c7e300b500e6333802b00662b8404886670cda122c0158aef162219bc01c8a768143220490040918056199c5708aef0cda122c31a821d0bb6160c55f83ad024502360ed82f1157d00e654882af08de0eec39e8ad1040e223417240298cce20d2009c051024e03b40468039002600a41b18091019e0284078868d025e4492014c5450d49004e93b80ed1cea006401586510026047c01c8043241224ec1a18028825f0d8c94782731429004e93b811f01da0234340887b0c5214742f680a90072006433d87eb0fe61d4c00985510a3e03c435240139aea004c00640918122023c79981a881db023409380ed1e4e00e42ad80d114620234340862903d2478a093c365070d0486093866d08be172c2a08a30820f047c16640a78d46118450a408d805649dc0534039807201440159277023e147c0038043003241d490440398072014491c811f0056023431b86290ca219b400c86750fd6072c3df8511219a44ec20483430241023601c9239023e014401586a50d42177c0e58f790a22047c0288a1501422f440808343166a196415586770fd61fc439c86bb059218441038861183d00e691c811f00a200ac42e80390a1e1fb431786290a0a1a943508a151c9e123441f4039a472047c015805114de1964003803300722b64267867515ce1fac14d802b15b2133c56486912402041c0ff40398056076c91c811f00a21a0432683c910ca00e420480190ace2c2c336808c82530a8c00f4121983e306c8fa8c1c807b186401e40f980560484574407b836a09fc03d86f301f1044e0898a7e82430d0c5fe411b803219ea081c62d0c96040a05cc0b90911017605c805c822f02e4607411581723c12088c0b90375043e05c8284804b02e4012410d817249fa085c0b92635042605c92b681ff02e43cd40fd81721ab207cc0b902f103de05c935881df02e497740eb81724a7a074c0b90f51037e05c879c81ab02e492440d39b1a329a066c02b1d790326606802b121d03165798343180902fe0158062812702fc06480d3092600ac0628093053a0332069c05b017d034606188b4819b0d1c0bd4093818a01441a180931809032605f826519c903160158ab2817f00ac11c40bd870e1ffa05dc64d0c92138a02bc1570ffe015a046c17108390216042808c817302ec01580bd017102ee1a380b9817202ec062811f005602fc028885a817f02e405d80c5023e02fc02880b8818b499405d40bf868621fa05cc0b9005617cc42780bd8682213205dc875068600ac42740b9a12a00ac4358343110502de5e0834300562a6a059c02b11d902c6326883503b102be28787ec815715a46c3898c814f047c0e540a3866a09da04ed16522f60df488f40959c7638f434740578efa015c3234087818611aa03bc03700770d0c04a401d888a119200cc01d1cea021c00c801d002e0c3c01d8a2f130900ee04384bf007600740438017061e006404e8077075a3c4c32b88bf0415027600b84cb003a021c187830a810f00ac0cd8e750039006600c802b0ce63bf44064019805600642648043808600ca00cc01903fa00ac00e84bf013a00cc6ab88db069629240438e7a813b134c1f5408788f211dc1098086803300ac00e84bf013a0c5405380a30a36006473d40a7803a00ac08c80a3906213244c2409d8056065c1a391ae803b029c051801d0222045c04e40a7803a1b64053830d0219029e25f8ef500770874043401d814600ac01d8347003900ee36c89a30056029c32b8985134600ec2ba84bf01da259402d40a78056144c2b284bf0cee47443f587e90f5a123c161801c80771b644d18513007615940fe82db097e0444329836f0bc6184c45987eb0fd2470c3d687bf091e070c1bc81f10e6500ee4d185650ce61b6425f8513007615ec33b91d10fd61fa43d6848f058600ac038403b8db2144c326913b007622fc32981108077117401d83b706e1028e4d3803a813b07ac2df810c81370d1c01940999e5e076a04ac099212a023604a87f10d76026c4ac808d12ba0f544ab409b8b7e02744a99265013502764a7895b011a25743298947013a00240878282813b254c4ab80950fd61eb422e803b216a252a04dc1fd12b5)))) (q (q (ReplayFast.packedGroup 6 0x3afc74d8f17072a3d3401f80d9036e0a041af810c80af093402480571d763a5c7988edd1cb6116c14580de80af019406d80571d1a3b5c75a81b708b600943e8810880af015c22d84531df63e1415480cb1c45015e06d80571d2239340e0810a80af036c0db810b1df6395414080de801f003c00580af11520d4402b80bb1cea0db2007c0450a3e02bc32586290c921a8400785c506a2015e18c80ba801f011428f86290d42005401880af0c96192432686890b8a033c2cd8351001e3c8c1fe80e51e3d003e31486490c9a137c10c85850062192c316862b01b6030c7468ec91d6a06dc1fe845704fa3b1400783d3096a048402b8e50818700c402580e108d2111c96e86c3253603d427783fd1dd1012e3448276808b002c00a80af0096030c02280d719b6156c24240d78062192c31486490c9a3b4c3508f2d0b8a033c2cd85851eee3bdc1fe82a91ed21b3470f40c3801602bc325864901860a64148829508d6156c2e28ed31e5a3bdc7c68f110b0a0aa43bb8e1f0b92032c7c0404b815e192432682db03de096418c82ef09ce156c7968ead1dee1e0473640458c961924022804b1da63cb42e2824d0b0a3bdc05ec4ef25361b0c96e404b8c9219340e7855b02a60dca022c3891e92073c1b940159b8a16242ad8def002a06dc32586490b8a16140578dc91baa373415481151b6a114c0658de68017011400580af1b9237746ea80f10b0a37140da80151b9a0aa408a8db501c2032c2358de70ab6114c6f74015849a3762005c04b008a03c42c280af01ae02f42c4854d0ab6002c0af80ba80170e1c3148631049a0c243ff80ed002a036c96e86c30d924a6c37984ef1dee3a4477281c30015005678d8e971dba005472d40f59e4613bc77640bd820218a431880f50b3e0e5418480ed017903d601880bb02ba0d4407a83fd1e7903d607f8f2301ea3d8207fc0ff1e363a5c7988e5b08b20a3406f40ff80ca4b7436180f51ea23a847b68459021d03d6325864d0c9e0f4c152844718fa062c96e86c5184a00fc0c48e11084237fa06bc649008a19342718031009600fc02280f1015e055c0a8839506a2035c79e83fd1ea23c7c7b68ea1036a045a06bc64b0c9a0f4c22383e50569012e02280f1015e192c326864f1d8200c406b8ec907fa3b141e98433088e3b34701845101ea39440258e2f07c23a3207acebb04fe06fc37c40d79d76036c2cf83951d6a01241d78e5080931924326815709c5011602480f10b0a02bc325864d0062027c0228deb015b3ca47b983fd1ece0f4c2238e1d1e8a0aa41268ef2808b00c4057864b0c9a03cc6ea8ddd1bc609fc03583fb1bc20f4c2198447084a379c6da8451008a035c05681b51b8903ce018864b0c9a1a2420083ff1ec2039607a83d2813f372476483ff1da10126057803100923724034ced108022d24762404981e2192c018859f0b32161432680f3009211a41e980e100d202466ea84011e3d012601880f10b0a01246ea8f311dba10049578f1f2536111c3618dc71c15012621280f10d161a2402482dc80d301a42008dcd055236d2034cee905523852024c0af072a00c406588d30122012477484011b99012631486a30b0a18c4326864f00d2078c1f7871925364c2437786c325ba37846ee8df31bce0e3c22a80fd0826039404f84d109960f0c02481fd1b723e5c80f409f8c9219341d98483098636e404f83df029e36f2079c0f10c521664351859f0b0a37ac7948f591f163bcc03280db04fe4abc15487192556387498480e10196234c2348f7f1ece10941c78455082203fc07784e91f1206bc2a540a588d6029423240f18c9619242e24091812237840268dc881db05740ab8db91c6e38c471f880f1c4d02be12980ed1e72376432680af086903b66ec804101da3d3478b86490c9a092400180f1006210047a286b709be3d042ad84551e923a6c0db811081e3192c31686290c9236aa076c0cf1bb23cf4068c3fd0061033e325864907d902be2128fad01573ce42238e0e812719248ae4091808200fc762408d9e9212d472f405f80be17c42f08da4810b36641e38d9a80bf0c946cf405b88aa1be2023c05f0f9900d66e68de30b1637ca018c035212a00c2021d265023d00d601587e4806300d401881fd005649943f24035805609b4018832f008d00c65f2802b0dc5001e0038034801b00ac1054007800e00340fa85bf002600ac02d400d806200ac0038043099e003408d87f30ea61fc435d8013005637dc298404f8056013a02dc043041623b437a804f82260d1c0794007805200d4793800704d60344199804f0d0200d428b83b11db1013e01a80290c0209ac0038149116900d600981d4801b003433780290122478a006c00d08ba19bc014809100b60234333866d091603b400680071f6e02143288125009e00d403e82ab058a08a45c7404f974e013c6b0408d8cce19bc0148091010a00ac0464035800e00a41dc8035209a1de47cf8942811b2bbc0468b108123199c006809100561a040b08d3e8123199c01c40858056199c0189005007339d40424031802602ca006c66f001a00a60098016801b00340148629015d00a600684650cce18a401585d70e820b92006c667006200346ad8d2d1aa6342c1f584291ad5003601886670cda122c014866f0ca200345c08b9f172a2dd4290814b16d5003601886670cda) (ReplayFast.packedGroup 6 0x20a2023c5dd0145011608d87eb0f5a01141d69241007e0b04017880a808b046c3f5829b0062002c0c3803f0f5a1774023820700a6083c7978343008a2fca023c1fd048a0cd418c8389007e0b04054881c808b14648918cb080830eb4040403f808600ac08d87eb0f5a026410387bf03b6159492083ad04ea207201ec4c30061009638e8024806b137401b84d7121a01e41184029869202da012c02b212a12ca002c0052091007e00282008033001443d4017800a478200ac0050d1d002600a821d00110056004801f053a002400a80890c7604a200ac0090b6a00a400c801502361fc435d8227005618443398d4500e100560048031003200ac01485b51ff6134433a87eb0f7e19cc00a807106961c4452c8a5514ba096c8014015805216d47fd84d10cea1fc435d801706ee007c1bd871104b600940ed834b14b6211400a8a52804b134459086110bc6217c130401b8a1e002a00cc5bf001307f40068019004a047c73a8ef500360d0c00486532412149c5fd4025800a041c0128019023e004c1a18c1d221e307c0f482d9070d009600c801b8026047c2574019a13a39d401b400b8016006405f400ba12a002a00cc3470199002e01580191d7a002c75340198056018c005c02b0016031402180c8802b194c1b787e9237e14ac3f9875309a63f5c35f86fb0aae17bc29680dd01a9002e064832f0015003e1dc8030801700ac005834313ad002e502834b1509001600d8031002a003c002864b0c9a3d3478b828100163cf41fd8f39004a09541e9860f1d7e109457e80aa801700140718f17001e3d3401880150c961924326800b1e7209541278ebf00060fdc35b91ef106a16147a0838b003208fc2778455085a172438c84251e024c2420884e91e2e005425f868b0c523a6c2af8115035e113200ac005002a095c01a81550125005600a8034804b003c01f4015807a001412b8093000a095412b8025002a3afa012c00502b63d1200ac00500820054127825700620ad40c58f17001e1a2c3448f4d1cbe3d2479c809500063a6c14080670382116c02680e703c6037401280f701fa1bac4434041800a0954025403f800a18a4324824f020500d600282571e89003e007801b84ae001200ac64b0c9a1b32007c00f000a038c7b8400f800a038c30c8f170c961924018846904aa033c2e28ebf1e7a093c2c28003055213bc70780ab0e420cd4065838d07f61d7c7a08f4508a2156c0aa808d07e1001601a80150036001422e800e802b4b6c00a401b802a00c4002864b0c92193400d8de1106a117400c842c80370054002864b0c9219341ed83d2802b005400d8dea807b156c2c44015806a0054007c0310c9619341e9800f0081005600a80310082006e326800f801e19242ad84de802b109400a84471f5a385a00ac00508ba193432586890d16006c2aa800f000a1a2c317845d0866015400286191f16003c31486490c9a001c053803d0d46164c2dc8ef30b16122a007c0050d16192c31486490c9a18bc0078031007e005401a8041075a0f4c2198447084a117428188351ee63dfc70e84570726186435083a7023a046c35787eb0d9e1eb43aa924108250106975806c806b00d400240158c9a192c00a8649000a0f441e94015802a00fc0078005008e16240208e970092036c30c8e4d1d620704140845b04a6017474640418c32010401883fd08ba015c0db80d908c6153403280451ef602ec140845b02ba017405c8e451d92062c0cc80591c2d0116020805b08b6114c0228f8480b706dc088805b0502093477d405b836e03640864057836e036430c8f3108b60434145824d1db9011e324864d07a2011c02b84531ec63d9202bcea100ae18647b64057836e3c7c06d828100ba094c76240479d4206dc78f80651ec2186422b8f6d004a4ae40248e63017612d40ae91091c8500fe00a800f000a00fc736804700923e22023c031001e192c32684011ed20f4c22384251f5a387a01fcead03663cb430c8f8d0502036c018803f1ed201041fe810d1eee11547c080458b72173a01fcf2d0502192c32683d30866111c7c0805b1c3d005600780050c96193401880150b1211741e98f3907fa3cf401ac5b907ed0056018800f0d16192c324864d1e8a157c20083ff01623ce479e804702d1003e34586490c9a003c6f780151b7a192432684df007e378c25a80351bb100fe32680050c92137c22e864b07a637840928031097e0f7408d88a708090056324864d002a00fc2718dea806b378c22b806b1baa0014325864d08ba0f4c6e28de1036e0e3430c8df3004a4ba41f8824d006900fe324864d102d00566ec868b0c9219340ab800f9bd6157c41a400b8c9a192c1e9868b0d12234c16e4005801602bc345864b0c9200c400785c50b0a00546ea8deb1b9200fc6f083fb1bc616642cf8df31b9a13bc05282a90e3236d4984808f01c2032c2348de7084a00146e882910afa157a01fc64b0c9a1a2407240158c961924057800f0b8a1614018801500d2192c32480af001e17142c28015169200c4005800f0c96192405785c50b0a00542cc859f007e100404880bd1dd100fe0328f291f163bcc06d828100c20aa438c92ab1c3a4c2407080cb11a611a47bf8f67084a001422a8f0d01de06bc43c40158062192c326809f01e602b2007c64b0c92171400780450a3e0054057858500ae)) (q (ReplayFast.packedGroup 6 0x2dc031800d097e00ac016803b0102028c04480a90556158c03d8079001e407201dc0210072021c39a80bf00c6037a018c00d097e01ca016c4bf0132025c04a807b00e601e2014ce9f24010086006802b018a009401d8020804f0034062833500ea00ac2cb83e507a5005e68f8d230be2346a006c0c90019004e028800f1d2a0dfc916400d8072003439a86db0059003600b80b7001a01ac01c80cf0056024431b865100260304013855f009611cc0148041011202340518563055601f41d6800f093601e2014c51f002e003403180cf00ba0202009c0910ca2005c05b806307ee003403580cf0056012409a80d701aa01e4152803d08de00a4040809f014e02e401885f9001e0d2c906916f224e467422c80128053005c05b804901ae01e401e806307ee00a2024c017016e017c02a804880bf02443288017016e003403180cf010200c402ec56f0175012600b80b700c60fdc0068039019e00ac020808d01460aac30280850bc201c48d484a521ed010695980318a3e14bc024855e805b005c05b800d00d6018c06788f7014202bc05480550ac617a41698610802f033c02f806307ee00c40168017026e018200bc02d01c600e4020805d08d60394319846900c60fdc0188061088a005a030d17922c60df488e404180c60fdc018806b019e0184190804122f1017601680e30072157c235402d807201fc016805d01820b3c39a402980aa462a006c02900c600e40158065007200ac045803900c60fdc006808f0052033c8c580691ae20d5402f917a811f2e345bf8055007a462a045c05501b1003604886370072033c015808b0042033400689e081170d1c014c063007200ac04e80a500520fdc05b8055231600f403c80ad145e0d2c05a4029819e00e4045809300c6027416f8735011e034c01480b70a92015414740d38072023c067807900a2034c8be4069807a01e202ec06f11ed001e02e8006808301a40204025804a001a01ac035000d034e03480d281cb44f40034045808a001a06fc06906d5036e194800681b301a429140d781f6001a06ac145000d033e8f38006819b414c00340cb8752001a064d24f000d031626e8006818719ac00340bf8cce001a05ec069190d02ee0348c9a816f01a405b40b980d2227a05ac069144902ce0348c94816301a464240af80d225aa056c06912e102ae0348968815301a44ba40a780d22a8a052c069154d028e0348aaa814301a44b6409f80d2324204ec069193902660348b4e812f01a449a409580d22d32049c06916a5024633f8006811f01a4645408d80d22d5a045c069194d02260348c98810b01a4652408180d2328203dc4db000d01d626b800680df0cc4003405f80d20db2029c03f001e089a027c24f000500a603091dd1111003601b800707e601a41e780070b8601a4014800700d2013c2dd806d001a135c03a8349154e2a8c55085e900aa158c037858c809f00cc03d8039069201a40298aa70116076a006c00700be135c28980810072013c00685c104cd0206003805f0a26135c8b885c30662170489e863709360eb40348063010225ec034808515422c3c1aa8338810b01a411788ba810329bc53a822f14e101ee034802880f301a40594073801e0282038c6630bc215a402a87b680db196c32e80f880d717040034069a12a001a032c347162d00c604e803121b1018e2dd800680c3001c28c851305ad013e0038025246e013a02fc03908c901762ee831d04be110c00a405b9f66119202cc12b05fd013e027855e8087010c15c40579f620344854403187f600c202ac3e70061014e263803080a31334018404f89d2152a005c4fd0015013620c800a809714fc00540498a16002a023c0390875011601c8384808715d4039404180620cec0eb89b70b562a9201cc5c3000f00ac01c800680130d541154007863e0024003403f80be0212006c47500150026197800d24ca0022003c0510056001c0e5400d800e0032009c0dd00f5001e0fe92650062046c3f587ad0056001c85a8f12800f010c027803f000e24b401f834b02361fac3df85650f5a3cbc1039241075a09d40038a03068600fa003c03f02361fac3df87ad008a0124003856524823cbc1a383ad040e09d41a18a13002627ea003c045007e046c3f5800705260d0c0234007808a046c3f5829b00622334003803f02020102024c04502361fac14d8031119a001c01f87ad00920404110804186862fcc02380411b7d0126022811b0fd60a6c01888cd0cae001c01f87f10d761efc3d682930686011c10a83d5141e0f244144047867e2832022c34b007d001e01f8343007e07f408d87eb009204041498207008a17741a3800717820c4c04b4007800e0124080803f02361fac2b2829300161fa432b84730099001e01f811b0fd6001c02388248093046c3f5803f000e011c16087ad009200fc025800702361fac02382c1016a202c2b2803f05822614236803f02361fa432b804d85861ad2025c11b0fd600fc003804705821eb4797880a808f146405481ad015217740808e670525011601f811b0fd61774022810105260d0c1038007008e0464051404783fa046c3f5803f008a04041a180070526081c16087ad008e01261d692411015011e4428519008e0c640ad849b049e13ea003c11b0fd60a6c018800b030e00fc3df87ad000e2fcc5fb8653042a) (q (ReplayFast.packedGroup 5 0x4012803908ca000c022801b000200241b3868101863864137800b003d003e004800501c20004012803908ca000c1b383690026030c12482bd001e169c00d928f067a013470c400f80c6011400040058012000c09580008007018c0008025007200240618087008d000601c8003000200bc0144001800a018c001860500020054035800d097e003c011803f043e1ecc3a380111ed60a5a008cd1d1a461784690400f801e0b42001c009000a036c000800d018a00ac48b812d00c60fdc1ab90a880030014035800d0056005c00c8035000a00540048063003200341fb800301b6109401580c5025a429c09b8fb10a6e3eb4000400380560034062800901b604b4035800f121a015c19a8255049e00440014019801a0014062800901b601ac021800d000a002403580db07a600ac062812d00c6429c1a2890c802f0054002806b00c6003425f8605003a00840078023004e3cec00c8017005a158c2f885e90e5e35a2016c0f908de3efc1a380ba802f005c2f480c6804f002406d802707a600a612f80188047002406d8f4f230e00641e94021800a0024031860500d6036c00680c5007e3d3c00c83d30086461a00ec00901b600ac14f8f4f00320f4c8c3800f056d0056004800501b601e2002c0630009004600482db214200041a79090800b004c002806b004600e41fb84650022016c010906d01a241ba008c00d004601ec00e83210029001601c8745007200141e6846a800b001412a800504924004004800304fa4054809845b05b63f7406e81b701d20fdc00840218892112c00a40058012003400982db000a40548b59195226e05540ad90e7215a0f8c37b925d0796013a002c06b0012030c16d802104be404c12c900108b60a0401482f905f63f74002900b01ba06dc1b0837d01d607cc3d2402980720034009807b1f9200a4029900c80530704033845b00120b6c8ee83d3201e12d409e92b90f4e111c7ce40218026020c01c846a80270024015835a801301ac0158063002600b401c800901f203644d7800f045d00260108013007200b4031806d005600c404d8031001a12fc2938009064e01548f2918f001e1d245d288071fa1002600684bf005200245d04029801a12fc0144031801a12fc0188033013e00a600780288067149c1938055006602ca018c0bd006202c2019c00f23c900b603c8039001a01ec0098063004200b401980b7014202b4055805505c500ce006807b00fd00b6015800d00f63412009c03b005a0d1c009800d097e00ac589803700f62b8c0398af0802700b4031802100720d1c00684bf005600cc58b8b0b006e01ec56d800f1d2a1e8c0098556805b) (ReplayFast.packedGroup 2 0x5601dc037806b00120004001800b07a60014012800d09c2001c0008009001a0554127808300b1002e004800d005601ec1ad40058002009401c886c80070004012803910da0024000800306d2009401c8063000a0384007800b0b4e032c25e826e8017003c00280e100c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36309 : (runProg 6 (evenMask 217) (s36309,get4 s36309 0) p36309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h80 h84 h86 h88 h93 h100 h103 h104 h107 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36309 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R (R Z6829 u28 28) u88 88),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4969 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R (R Z5556 u93 93) u107 107),Z1833,Z1833⟩,⟨Z2860,(R Z6044 u80 80),Z2860,Z2860⟩⟩,⟨⟨(R u84 Z181 84),(R Z4403 u93 93),(R Z7042 u88 88),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),(R Z5330 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5629,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6264,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4737 u12 12) u93 93),Z7370,Z440⟩,⟨Z1389,Z5398,Z1389,Z1389⟩,⟨Z2336,(R Z5705 u100 100),Z2336,Z2336⟩,⟨Z3446,(R Z6454 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4845 u12 12) u100 100) u117 117),(R Z7741 u28 28),(R Z646 u93 93)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5471,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u116 Z2602 116),Z5831,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3713,Z6662,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u12 12) u100 100),Z6878,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4986,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1922 u117 117),(R Z5575 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),Z6092,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u86 Z287 86),Z4451,(R (R Z7118 u28 28) u88 88),(R u86 Z287 86)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5346,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2187,Z5646,Z2187,Z2187⟩,⟨(R Z3258 u128 128),(R Z6318 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z483,(R Z4789 u12 12),(R (R Z7449 u28 28) u80 80),Z483⟩,⟨Z1432,(R Z5414 u117 117),Z1432,Z1432⟩,⟨Z2402,(R Z5749 u117 117),Z2402,Z2402⟩,⟨Z3506,(R Z6504 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z685,(R Z4867 u12 12),Z7812,Z685⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z5858 u117 117),Z2651,Z2651⟩,⟨Z3758,Z6724,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4098,Z6900,(R u1 Z39 1)⟩,⟨Z958,Z5006,Z958,Z958⟩,⟨Z1960,(R Z5593 u100 100),Z1960,Z1960⟩,⟨(R u121 Z2961 121),Z6136,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4535,Z7157,(R u71 Z320 71)⟩,⟨Z1288,(R Z5362 u100 100),Z1288,Z1288⟩,⟨Z2243,(R Z5665 u100 100),Z2243,Z2243⟩,⟨Z3341,Z6366,Z3341,Z3341⟩⟩,⟨⟨Z522,(R Z4808 u12 12),(R (R Z7578 u28 28) u88 88),Z522⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2437,Z5780,Z2437,Z2437⟩,⟨Z3606,(R Z6546 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z723 7),(R Z4897 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5512 u93 93) u107 107),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5966,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3805,(R Z6749 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4297 u117 117),Z6963,(R u65 Z71 65)⟩,⟨(R Z1046 u22 22),Z5314,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2072 104),Z5610,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3032 57),Z6200,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4608 u107 107) u117 117),(R Z7250 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1361,Z5380,Z1361,Z1361⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5682 u100 100),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3386,(R Z6410 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z594 u80 80),(R Z4827 u12 12),Z7627,(R Z594 u80 80)⟩,⟨Z1586,(R Z5447 u100 100),Z1586,Z1586⟩,⟨Z2507,(R Z5805 u107 107),Z2507,Z2507⟩,⟨Z3653,Z6602,Z3653,Z3653⟩⟩,⟨⟨Z811,Z4949,Z811,Z811⟩,⟨Z1768,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1768,Z1768⟩,⟨Z2826,Z5998,Z2826,Z2826⟩,⟨Z3837,(R Z6786 u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3895 u12 12),(R Z6835 u88 88),(R u1 Z9 1)⟩,⟨Z873,(R Z4973 u93 93),Z873,Z873⟩,⟨Z1871,(R (R Z5562 u93 93) u117 117),Z1871,Z1871⟩,⟨(R (R Z2875 u103 103) u117 117),Z6056,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4420 u93 93),Z7061,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5334 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5634 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6284,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4742 u12 12) u107 107),(R Z7403 u80 80),(R Z462 u12 12)⟩,⟨Z1393,Z5402,Z1393,Z1393⟩,⟨Z2346,Z5715,Z2346,Z2346⟩,⟨Z3470,Z6468,Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),(R Z4849 u12 12),(R Z7748 u28 28),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z5476 u107 107),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2631,Z5835,Z2631,Z2631⟩,⟨Z3725,Z6690,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u12 12),(R Z6886 u80 80),(R u65 Z27 65)⟩,⟨(R u86 Z909 86),Z4990,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5579 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6104,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u86 Z293 86),Z4467,(R Z7130 u28 28),(R u86 Z293 86)⟩,⟨Z1235,Z5350,Z1235,Z1235⟩,⟨Z2196,Z5652,Z2196,Z2196⟩,⟨Z3317,(R Z6326 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z487,(R Z4793 u12 12),(R Z7465 u80 80),Z487⟩,⟨Z1436,(R (R Z5419 u93 93) u100 100),Z1436,Z1436⟩,⟨Z2408,(R (R Z5757 u107 107) u117 117),Z2408,Z2408⟩,⟨Z3522,(R Z6518 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4873 u12 12) u107 107),Z7829,(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5498,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z5865 u117 117),Z2657,Z2657⟩,⟨Z3763,Z6731,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,Z6913,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5022 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1965 104),(R Z5597 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6168,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4556 u107 107),Z7181,(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5367,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,(R Z5669 u100 100),Z2248,Z2248⟩,⟨Z3355,Z6374,Z3355,Z3355⟩⟩,⟨⟨(R Z544 u107 107),(R (R (R Z4814 u12 12) u93 93) u100 100),(R Z7588 u28 28),(R Z544 u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5435,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z5785 u117 117),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3613,(R Z6558 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),Z4937,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5516 u93 93),Z1746,Z1746⟩,⟨Z2735,Z5974,Z2735,Z2735⟩,⟨Z3820,(R Z6754 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4306,(R Z6984 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1108 86),(R Z5318 u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5614,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z3046 121),Z6208,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4633 u117 117),Z7265,(R u1 Z392 1)⟩,⟨Z1368,(R Z5385 u107 107),Z1368,Z1368⟩,⟨Z2295,(R Z5687 u100 100),Z2295,Z2295⟩,⟨Z3413,Z6418,Z3413,Z3413⟩⟩,⟨⟨(R Z598 u80 80),(R Z4831 u12 12),(R (R Z7694 u28 28) u88 88),(R Z598 u80 80)⟩,⟨Z1598,(R Z5451 u100 100),Z1598,Z1598⟩,⟨(R u57 Z2518 57),(R (R Z5811 u107 107) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z6618,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z821 1),Z4953,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1787,(R Z5532 u93 93),Z1787,Z1787⟩,⟨Z2830,Z6008,Z2830,Z2830⟩,⟨Z3858,(R Z6792 u80 80),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R Z6844 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z4977 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R Z5566 u93 93),Z1893,Z1893⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6066,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4425,(R Z7085 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5338 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z5638,Z2171,Z2171⟩,⟨Z3211,(R Z6298 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z473,(R (R Z4747 u12 12) u117 117),(R Z7416 u80 80),Z473⟩,⟨Z1424,Z5406,Z1424,Z1424⟩,⟨(R u126 Z2384 126),Z5736,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,Z6482,Z3489,Z3489⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4855 u12 12) u117 117),(R Z7755 u28 28),(R u30 Z655 30)⟩,⟨(R u1 Z1668 1),(R Z5480 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2637 u52 52),Z5842,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3735,Z6713,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u12 12),(R Z6890 u88 88),(R u65 Z31 65)⟩,⟨Z935,(R Z4994 u100 100),Z935,Z935⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5585 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6118,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4486 u100 100),Z7145,(R u7 Z306 7)⟩,⟨(R u57 Z1250 57),(R (R Z5354 u100 100) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R Z5657 u100 100),Z2204,Z2204⟩,⟨Z3321,(R Z6346 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z491,(R Z4797 u12 12),Z7494,Z491⟩,⟨(R u84 Z1440 84),(R Z5423 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2418,Z5766,Z2418,Z2418⟩,⟨Z3546,(R Z6530 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4882 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R Z5504 u117 117),Z1715,Z1715⟩,⟨(R u116 Z2693 116),(R Z5871 u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3780,(R Z6738 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4266 u100 100),(R (R Z6935 u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),Z5035,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),Z5602,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6178,Z3018,Z3018⟩⟩,⟨⟨Z334,Z4582,(R Z7198 u80 80),Z334⟩,⟨(R Z1336 u94 94),Z5371,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2256,(R (R Z5673 u100 100) u107 107),Z2256,Z2256⟩,⟨Z3373,Z6386,Z3373,Z3373⟩⟩,⟨⟨Z576,(R (R Z4819 u12 12) u93 93),(R Z7593 u28 28),Z576⟩,⟨Z1557,(R Z5439 u117 117),Z1557,Z1557⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5790 u107 107),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3637,Z6570,Z3637,Z3637⟩⟩,⟨⟨(R Z754 u80 80),Z4941,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,(R Z5520 u93 93),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),Z5982,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3825,Z6760,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4351,(R Z6997 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u94 94),Z5322,(R (R (R u86 Z1124 86) u88 88) u94 94),(R (R (R u86 Z1124 86) u88 88) u94 94)⟩,⟨(R u57 Z2089 57),(R Z5618 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6232,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4666,Z7271,(R u65 Z418 65)⟩,⟨Z1375,(R Z5389 u107 107),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5693 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,Z6428,Z3424,Z3424⟩⟩,⟨⟨Z615,(R Z4835 u12 12),(R Z7709 u88 88),Z615⟩,⟨(R Z1603 u93 93),(R Z5460 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2548 121),(R Z5815 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z6632,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z828 1),(R Z4957 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R Z5544 u93 93),Z1791,Z1791⟩,⟨Z2836,Z6020,Z2836,Z2836⟩,⟨Z3862,(R Z6808 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3973 u12 12),Z6857,(R u65 Z19 65)⟩,⟨(R u86 (R u84 Z901 84) 86),Z4981,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z1902,(R Z5571 u93 93),Z1902,Z1902⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6076,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4434 u107 107),Z7099,(R Z268 u22 22)⟩,⟨(R u71 Z1175 71),Z5342,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z5642,Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6308 u80 80) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z479,(R (R Z4785 u12 12) u93 93),(R (R Z7437 u80 80) u88 88),Z479⟩,⟨(R u84 Z1428 84),Z5410,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2391 126),(R Z5743 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R (R Z6496 u28 28) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4863 u12 12),Z7778,Z663⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2645 116),(R Z5853 u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3752,Z6718,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,(R Z4076 u100 100),Z6894,Z35⟩,⟨Z943,(R Z4999 u100 100),Z943,Z943⟩,⟨(R u104 Z1954 104),(R (R Z5589 u100 100) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),(R Z6128 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4500 u100 100) u117 117),Z7151,(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5358 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z5661 u100 100),Z2210,Z2210⟩,⟨Z3326,Z6356,Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),(R Z4803 u12 12),Z7535,(R Z514 u12 12)⟩,⟨Z1458,(R (R Z5427 u93 93) u117 117),Z1458,Z1458⟩,⟨Z2426,Z5772,Z2426,Z2426⟩,⟨Z3564,(R Z6538 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4889 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5508,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5958,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3787,Z6744,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R Z6943 u80 80),(R u65 Z67 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5051 u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1996 7),Z5606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6188,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4594 u107 107),Z7220,(R u7 Z339 7)⟩,⟨(R Z1340 u94 94),Z5376,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2281,(R (R Z5678 u100 100) u107 107),Z2281,Z2281⟩,⟨Z3380,Z6400,Z3380,Z3380⟩⟩,⟨⟨Z586,(R (R Z4823 u12 12) u93 93),Z7608,Z586⟩,⟨Z1566,(R Z5443 u100 100),Z1566,Z1566⟩,⟨(R u104 Z2482 104),(R Z5799 u107 107),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3645,Z6586,Z3645,Z3645⟩⟩,⟨⟨Z778,Z4945,Z778,Z778⟩,⟨(R Z1762 u100 100),(R (R Z5524 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2815 126),(R Z5990 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3829,(R Z6780 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4376 u93 93) u100 100),Z7031,(R Z163 u12 12)⟩,⟨Z1129,Z5326,Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5622 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6248,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4702,Z7289,(R u65 Z427 65)⟩,⟨Z1381,Z5394,Z1381,Z1381⟩,⟨Z2325,(R Z5697 u100 100),Z2325,Z2325⟩,⟨Z3430,Z6440,Z3430,Z3430⟩⟩,⟨⟨Z623,(R (R Z4839 u12 12) u100 100),(R Z7733 u28 28),Z623⟩,⟨(R u30 Z1608 30),Z5467,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5826,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z6644,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z847 65),Z4964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5551 u93 93) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2842,Z6032,Z2842,Z2842⟩,⟨Z3868,Z6814,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z6831 u88 88),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z4970 u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5558 u93 93) u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2869,Z6046,Z2869,Z2869⟩⟩,⟨⟨(R u84 Z184 84),(R Z4415 u93 93),Z7045,(R u84 Z184 84)⟩,⟨(R u7 Z1141 7),(R (R Z5331 u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5631,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6266,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z446,(R Z4738 u12 12),Z7379,Z446⟩,⟨Z1390,(R Z5399 u117 117),Z1390,Z1390⟩,⟨Z2342,(R Z5707 u100 100),Z2342,Z2342⟩,⟨Z3447,(R Z6456 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z647,(R (R Z4846 u12 12) u100 100),(R Z7744 u28 28),Z647⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5472,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2611,(R Z5832 u117 117),Z2611,Z2611⟩,⟨Z3716,Z6664,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4010 u12 12),Z6880,(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R Z4987 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5576 u93 93),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z2946 57),Z6098,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,(R Z4453 u117 117),(R Z7120 u88 88),Z288⟩,⟨(R (R Z1205 u20 20) u22 22),Z5347,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2188,(R Z5647 u117 117),Z2188,Z2188⟩,⟨(R Z3259 u128 128),(R Z6320 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z484,(R (R Z4790 u12 12) u107 107),(R (R Z7450 u28 28) u80 80),Z484⟩,⟨Z1433,Z5415,Z1433,Z1433⟩,⟨Z2404,Z5751,Z2404,Z2404⟩,⟨Z3517,(R Z6506 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z696,(R (R Z4869 u12 12) u107 107),Z7814,Z696⟩,⟨(R u65 Z1700 65),(R Z5495 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R Z5859 u117 117),Z2652,Z2652⟩,⟨Z3759,Z6725,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R Z6907 u28 28),(R u1 Z40 1)⟩,⟨Z969,(R Z5012 u107 107),Z969,Z969⟩,⟨(R u104 Z1961 104),(R (R Z5594 u100 100) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2962 121),Z6138,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4553 u107 107),Z7160,(R u71 Z321 71)⟩,⟨(R u30 Z1293 30),Z5363,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2244,(R Z5666 u100 100),Z2244,Z2244⟩,⟨Z3351,Z6368,Z3351,Z3351⟩⟩,⟨⟨Z525,(R (R Z4809 u12 12) u117 117),(R Z7580 u88 88),Z525⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5432,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2448 u103 103) u107 107),Z5782,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3609,(R Z6548 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4899 u12 12) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1737,(R Z5513 u93 93),Z1737,Z1737⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5968,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3806,Z6750,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R Z4298 u117 117),Z6964,Z88⟩,⟨(R Z1047 u22 22),(R Z5315 u100 100),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u104 Z2076 104),Z5611,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3033 57),Z6202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4610 u107 107),(R Z7253 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1363 u28 28),Z5381,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z5683 u100 100) u117 117),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3388,(R Z6412 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z595 u80 80),(R Z4828 u12 12),(R (R Z7689 u28 28) u88 88),(R Z595 u80 80)⟩,⟨Z1588,(R Z5448 u100 100),Z1588,Z1588⟩,⟨(R u57 Z2509 57),(R Z5806 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z6604,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),Z4950,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R (R Z5529 u93 93) u100 100),Z1770,Z1770⟩,⟨Z2827,Z6002,Z2827,Z2827⟩,⟨Z3839,(R Z6787 u80 80),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R Z6839 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4974 u93 93),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1879,(R Z5563 u93 93),Z1879,Z1879⟩,⟨(R Z2876 u103 103),(R Z6058 u88 88),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4421 u100 100),Z7065,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5335 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5635,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6292,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z469,(R Z4744 u12 12),(R Z7404 u80 80),Z469⟩,⟨Z1421,Z5403,Z1421,Z1421⟩,⟨(R u126 Z2377 126),(R Z5723 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,Z6472,Z3471,Z3471⟩⟩,⟨⟨Z652,(R (R Z4850 u12 12) u107 107),(R Z7750 u28 28),Z652⟩,⟨Z1659,(R (R Z5477 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2632,Z5836,Z2632,Z2632⟩,⟨Z3727,Z6698,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u12 12),Z6887,(R u65 Z28 65)⟩,⟨Z910,(R Z4991 u100 100),Z910,Z910⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5580 u93 93),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2950 121),Z6108,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,(R Z4470 u100 100),(R Z7133 u28 28),Z295⟩,⟨(R u57 Z1239 57),Z5351,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5653 u100 100),Z2198,Z2198⟩,⟨Z3318,(R Z6328 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z488,(R Z4794 u12 12),(R Z7468 u80 80),Z488⟩,⟨(R u84 Z1437 84),(R Z5420 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2409,(R Z5758 u107 107),Z2409,Z2409⟩,⟨Z3524,(R Z6520 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4874 u12 12) u107 107),Z7837,(R Z703 u94 94)⟩,⟨Z1706,(R Z5499 u117 117),Z1706,Z1706⟩,⟨Z2658,Z5866,Z2658,Z2658⟩,⟨Z3775,(R Z6733 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4256,Z6925,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R Z5023 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1966 104),Z5598,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6172,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4562,(R (R Z7192 u28 28) u80 80),(R u71 Z328 71)⟩,⟨Z1317,Z5368,Z1317,Z1317⟩,⟨Z2250,(R Z5670 u100 100),Z2250,Z2250⟩,⟨Z3357,Z6376,Z3357,Z3357⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4815 u12 12) u93 93),(R Z7589 u28 28),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5436,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2453 u103 103) u107 107),Z5786,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3632,(R Z6560 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z748 71),(R Z4938 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R (R Z5517 u93 93) u117 117),Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),Z5976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3821,Z6756,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4307,(R Z6989 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1112 86),Z5319,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5615,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z3048 121),Z6212,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4650,Z7266,(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5386 u107 107) u117 117),Z1370,Z1370⟩,⟨Z2306,(R (R Z5689 u100 100) u117 117),Z2306,Z2306⟩,⟨Z3415,Z6420,Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4832 u12 12),(R (R Z7696 u28 28) u88 88),Z599⟩,⟨(R Z1600 u93 93),(R Z5452 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2541 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z6620,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R Z4954 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5537 u93 93),Z1788,Z1788⟩,⟨Z2831,Z6014,Z2831,Z2831⟩,⟨Z3859,Z6800,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R Z6845 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4978 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R (R Z5568 u93 93) u117 117),Z1894,Z1894⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6068,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4427,Z7088,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5339 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,(R Z5639 u117 117),Z2173,Z2173⟩,⟨Z3231,(R Z6300 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z476,(R Z4748 u12 12),(R Z7420 u80 80),Z476⟩,⟨(R u84 Z1425 84),Z5407,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2386 126),(R Z5739 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,Z6484,Z3491,Z3491⟩⟩,⟨⟨Z657,(R (R Z4859 u12 12) u107 107),(R Z7765 u28 28),Z657⟩,⟨(R u1 Z1672 1),(R Z5484 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),(R Z5848 u117 117),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3737,Z6714,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u12 12),(R Z6891 u28 28),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R Z4995 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1951 104),(R Z5586 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2954 121),Z6120,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4490 u100 100),Z7146,(R u7 Z308 7)⟩,⟨(R u57 Z1251 57),(R Z5355 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2206,(R Z5658 u100 100),Z2206,Z2206⟩,⟨Z3322,(R Z6348 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z492,(R Z4798 u12 12),(R Z7518 u88 88),Z492⟩,⟨Z1443,(R Z5424 u93 93),Z1443,Z1443⟩,⟨Z2420,Z5768,Z2420,Z2420⟩,⟨Z3547,(R Z6532 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z4883 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R Z5505 u117 117),Z1720,Z1720⟩,⟨(R u116 Z2694 116),Z5872,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3782,Z6740,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4267 u100 100),(R Z6938 u80 80),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5038 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1992 7),Z5603,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6180,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4584,Z7211,(R u7 Z335 7)⟩,⟨(R Z1337 u94 94),Z5372,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2259,(R (R Z5674 u100 100) u107 107),Z2259,Z2259⟩,⟨Z3375,Z6390,Z3375,Z3375⟩⟩,⟨⟨Z580,(R (R Z4820 u12 12) u93 93),(R Z7594 u28 28),Z580⟩,⟨Z1558,Z5440,Z1558,Z1558⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5794 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3641,Z6572,Z3641,Z3641⟩⟩,⟨⟨Z761,Z4942,Z761,Z761⟩,⟨(R Z1759 u100 100),(R (R Z5521 u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2809 126),Z5984,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3826,Z6761,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4369 u93 93),Z7009,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5323 u117 117),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u57 Z2095 57),(R Z5619 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6236 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4675,Z7274,(R u65 Z421 65)⟩,⟨Z1377,Z5391,Z1377,Z1377⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5694 u100 100) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z6434,Z3425,Z3425⟩⟩,⟨⟨Z618,(R Z4836 u12 12),(R Z7714 u88 88),Z618⟩,⟨Z1604,Z5461,Z1604,Z1604⟩,⟨(R Z2556 u117 117),(R Z5816 u107 107),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3674,Z6638,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z840 65),Z4959,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5547 u93 93) u117 117),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2837,Z6026,Z2837,Z2837⟩,⟨Z3863,Z6810,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u12 12),Z6860,(R u65 Z20 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4982 u107 107),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z1919 u103 103),(R Z5572 u93 93),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6078,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z269,(R Z4435 u107 107),Z7100,Z269⟩,⟨(R Z1177 u88 88),(R Z5343 u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2183,(R Z5643 u117 117),Z2183,Z2183⟩,⟨Z3255,(R (R Z6310 u28 28) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z480,(R Z4786 u12 12),(R (R Z7441 u80 80) u88 88),Z480⟩,⟨(R u84 Z1429 84),Z5411,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2393 126),Z5744,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R Z6498 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4864 u12 12) u117 117),Z7791,(R u30 Z664 30)⟩,⟨(R u65 Z1692 65),(R Z5490 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),Z5854,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3754,(R Z6720 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,Z6895,(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z5000 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1956,(R Z5590 u100 100),Z1956,Z1956⟩,⟨(R u121 Z2958 121),(R Z6130 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4514,Z7152,(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5359 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z5662 u100 100),Z2212,Z2212⟩,⟨Z3335,(R Z6358 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4804 u12 12) u107 107),Z7549,(R Z515 u12 12)⟩,⟨Z1461,(R Z5428 u93 93),Z1461,Z1461⟩,⟨Z2427,Z5773,Z2427,Z2427⟩,⟨Z3572,(R Z6540 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4890 u12 12) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1727,(R (R Z5509 u93 93) u100 100),Z1727,Z1727⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5960,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3789,Z6745,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4291,Z6946,(R u65 Z68 65)⟩,⟨Z1023,(R Z5053 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5607,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z6190 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4596 u107 107),Z7223,(R u7 Z340 7)⟩,⟨Z1341,Z5377,Z1341,Z1341⟩,⟨Z2284,(R (R Z5679 u100 100) u107 107),Z2284,Z2284⟩,⟨Z3382,Z6404,Z3382,Z3382⟩⟩,⟨⟨Z587,(R (R Z4824 u12 12) u93 93),Z7609,Z587⟩,⟨Z1574,(R Z5444 u100 100),Z1574,Z1574⟩,⟨(R u104 Z2485 104),(R Z5800 u107 107),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3647,Z6588,Z3647,Z3647⟩⟩,⟨⟨(R Z779 u12 12),Z4946,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1764 u100 100),(R (R Z5525 u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z5992 u28 28),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,⟨Z3830,(R (R Z6782 u80 80) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4388 u93 93) u107 107),(R Z7038 u80 80),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5327 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5623 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6252 u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4703,(R Z7293 u80 80),(R u65 Z428 65)⟩,⟨Z1384,Z5395,Z1384,Z1384⟩,⟨Z2330,(R (R Z5698 u100 100) u117 117),Z2330,Z2330⟩,⟨Z3441,Z6446,Z3441,Z3441⟩⟩,⟨⟨Z625,(R (R (R Z4840 u12 12) u100 100) u107 107),(R Z7734 u28 28),Z625⟩,⟨(R u30 Z1609 30),Z5468,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5827,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,Z6650,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R Z4966 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z5553 u93 93) u107 107),Z1820,Z1820⟩,⟨Z2848,Z6036,Z2848,Z2848⟩,⟨Z3875,Z6817,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R Z6832 u88 88),(R u1 Z6 1)⟩,⟨Z859,(R Z4971 u93 93),Z859,Z859⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5560 u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6048,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4416 u93 93),Z7049,(R Z189 u100 100)⟩,⟨(R u7 Z1143 7),(R Z5332 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5632,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6268,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,(R (R Z4739 u12 12) u100 100),(R (R Z7400 u80 80) u88 88),Z459⟩,⟨Z1391,Z5400,Z1391,Z1391⟩,⟨Z2344,(R Z5708 u107 107),Z2344,Z2344⟩,⟨Z3449,Z6460,Z3449,Z3449⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4847 u12 12) u100 100),(R Z7745 u28 28),(R Z649 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5473 u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2613,(R Z5833 u117 117),Z2613,Z2613⟩,⟨Z3718,Z6670,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u12 12) u107 107),Z6884,(R u65 Z25 65)⟩,⟨(R u86 Z907 86),Z4988,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1924,(R (R Z5577 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4455 u117 117),(R Z7121 u88 88),(R u86 Z289 86)⟩,⟨(R Z1206 u22 22),(R Z5348 u117 117),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2193,(R Z5649 u117 117),Z2193,Z2193⟩,⟨(R Z3260 u128 128),(R Z6322 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z485,(R Z4791 u12 12),(R Z7461 u80 80),Z485⟩,⟨(R u84 Z1434 84),Z5416,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2406,(R Z5754 u107 107),Z2406,Z2406⟩,⟨Z3519,(R Z6508 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4870 u12 12) u107 107),Z7819,(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),Z5496,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z5861,Z2655,Z2655⟩,⟨Z3760,Z6728,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4105 u117 117),Z6909,(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z5014,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1962 104),(R Z5595 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2963 121),Z6142,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),Z7167,(R u71 Z324 71)⟩,⟨Z1296,(R Z5364 u107 107),Z1296,Z1296⟩,⟨Z2245,(R Z5667 u100 100),Z2245,Z2245⟩,⟨Z3352,Z6370,Z3352,Z3352⟩⟩,⟨⟨(R Z541 u107 107),(R Z4811 u12 12),(R Z7581 u88 88),(R Z541 u107 107)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5433,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z5783 u117 117),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3610,(R Z6554 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z4901 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z5514 u93 93),Z1743,Z1743⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5970 u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3808,Z6751,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4299 u117 117),Z6965,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5316,Z1049,Z1049⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5612,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3034 57),Z6204,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4614 u107 107),(R Z7254 u28 28),Z387⟩,⟨(R Z1364 u28 28),(R Z5383 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5685 u100 100),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3390,Z6414,Z3390,Z3390⟩⟩,⟨⟨Z596,(R (R Z4829 u12 12) u107 107),(R (R Z7690 u28 28) u88 88),Z596⟩,⟨Z1589,(R Z5449 u100 100),Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z6606,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z817 1),Z4951,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R (R Z5530 u93 93) u100 100),Z1771,Z1771⟩,⟨Z2828,Z6004,Z2828,Z2828⟩,⟨Z3840,(R Z6789 u80 80),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3935,(R Z6840 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z890 u20 20) u22 22),(R (R Z4975 u93 93) u117 117),(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨Z1885,(R Z5564 u93 93),Z1885,Z1885⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6060 u88 88),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4422 u100 100),(R Z7075 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5336 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5636,Z2164,Z2164⟩,⟨(R u126 Z3207 126),(R Z6294 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z470,(R Z4745 u12 12),(R (R Z7413 u28 28) u80 80),Z470⟩,⟨(R u84 Z1422 84),(R Z5404 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2380 126),(R Z5728 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z6478,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4852 u12 12),(R Z7751 u28 28),Z653⟩,⟨(R u1 Z1663 1),(R Z5478 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z5837,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3729,Z6706,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u12 12),Z6888,(R u65 Z29 65)⟩,⟨Z917,(R Z4992 u100 100),Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5581 u93 93) u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6112 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4473 u100 100),(R Z7136 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5352 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,(R Z5655 u100 100),Z2200,Z2200⟩,⟨Z3319,(R Z6338 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z489,(R (R Z4795 u12 12) u117 117),(R Z7470 u80 80),Z489⟩,⟨(R u84 Z1438 84),(R Z5421 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2411,(R Z5759 u107 107),Z2411,Z2411⟩,⟨Z3525,(R Z6522 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4875 u12 12) u107 107),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨Z2659,Z5868,Z2659,Z2659⟩,⟨Z3776,Z6735,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4259 u93 93),(R Z6932 u80 80),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5027 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1969,(R Z5599 u107 107),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6174 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4566,(R Z7194 u80 80),(R u71 Z330 71)⟩,⟨Z1322,(R Z5369 u117 117),Z1322,Z1322⟩,⟨Z2253,(R Z5671 u100 100),Z2253,Z2253⟩,⟨Z3359,Z6378,Z3359,Z3359⟩⟩,⟨⟨Z574,(R (R Z4816 u12 12) u93 93),(R Z7590 u28 28),Z574⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨Z2454,Z5787,Z2454,Z2454⟩,⟨Z3633,(R Z6566 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z749 71),Z4939,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R Z5518 u93 93),Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),Z5978,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3823,Z6757,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4308,(R Z6993 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1121 86),Z5320,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2083,Z5616,Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z6222,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4654,Z7268,(R u1 Z402 1)⟩,⟨Z1372,(R Z5387 u107 107),Z1372,Z1372⟩,⟨Z2310,(R Z5691 u100 100),Z2310,Z2310⟩,⟨Z3417,Z6422,Z3417,Z3417⟩⟩,⟨⟨Z605,(R Z4833 u12 12),(R Z7701 u88 88),Z605⟩,⟨(R Z1601 u93 93),(R Z5453 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2542 121),(R (R Z5813 u107 107) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z6626,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z825 1),Z4955,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1789,(R (R Z5538 u93 93) u117 117),Z1789,Z1789⟩,⟨Z2833,Z6016,Z2833,Z2833⟩,⟨Z3860,Z6802,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3959 u117 117),(R Z6847 u28 28),(R u1 Z17 1)⟩,⟨(R u86 Z895 86),(R Z4979 u100 100),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1895,(R Z5569 u93 93),Z1895,Z1895⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6070,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4429,Z7092,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5340 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,Z5640,Z2175,Z2175⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6304 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z477,(R Z4749 u12 12),(R (R (R Z7434 u28 28) u80 80) u88 88),Z477⟩,⟨Z1426,(R Z5408 u117 117),Z1426,Z1426⟩,⟨(R u126 Z2388 126),Z5741,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3495,Z6492,Z3495,Z3495⟩⟩,⟨⟨(R u30 Z658 30),(R Z4861 u12 12),(R Z7767 u28 28),(R u30 Z658 30)⟩,⟨(R u1 Z1674 1),Z5486,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2642 116),Z5850,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3738,Z6715,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u12 12),Z6892,(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R Z4996 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1952 104),(R Z5587 u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2955 121),Z6124,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4492 u100 100),Z7148,(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),(R Z5356 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R (R Z5659 u100 100) u117 117),Z2207,Z2207⟩,⟨Z3323,Z6350,Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4800 u12 12),(R Z7527 u28 28),Z493⟩,⟨(R u30 Z1450 30),(R Z5425 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2423,(R Z5770 u117 117),Z2423,Z2423⟩,⟨Z3548,(R Z6534 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4885 u12 12) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5506,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5954,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3784,Z6741,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4268 u100 100),(R Z6939 u80 80),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5048,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1993 7),(R Z5604 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6182,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4590 u107 107),(R Z7217 u28 28),(R u7 Z336 7)⟩,⟨Z1338,(R Z5373 u107 107),Z1338,Z1338⟩,⟨(R Z2264 u12 12),(R (R Z5675 u100 100) u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3376,Z6392,Z3376,Z3376⟩⟩,⟨⟨Z581,(R (R Z4821 u12 12) u93 93),(R Z7596 u28 28),Z581⟩,⟨Z1560,Z5441,Z1560,Z1560⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5795 u107 107),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3642,Z6576,Z3642,Z3642⟩⟩,⟨⟨Z768,(R Z4943 u107 107),Z768,Z768⟩,⟨(R Z1760 u100 100),(R (R Z5522 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2812 126),(R Z5986 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3827,(R Z6764 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,(R Z4371 u93 93),Z7016,Z141⟩,⟨(R (R u86 Z1127 86) u94 94),Z5324,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u121 Z2115 121),(R Z5620 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6240,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4695 u117 117),Z7275,(R u65 Z422 65)⟩,⟨Z1378,Z5392,Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5695 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,Z6436,Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4837 u12 12),(R Z7727 u88 88),Z620⟩,⟨(R Z1605 u93 93),Z5462,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2560,Z5817,Z2560,Z2560⟩,⟨Z3675,Z6640,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),Z4960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5548 u93 93),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2839,Z6028,Z2839,Z2839⟩,⟨Z3864,Z6811,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u12 12),Z6865,(R u65 Z21 65)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4983,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5573 u93 93) u117 117),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z6086,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z270 u22 22),Z4448,Z7103,(R Z270 u22 22)⟩,⟨Z1202,Z5344,Z1202,Z1202⟩,⟨Z2185,Z5644,Z2185,Z2185⟩,⟨Z3256,(R (R Z6312 u28 28) u80 80),Z3256,Z3256⟩⟩,⟨⟨Z481,(R (R Z4787 u12 12) u100 100),(R (R Z7445 u28 28) u80 80),Z481⟩,⟨Z1430,(R Z5412 u117 117),Z1430,Z1430⟩,⟨(R u126 Z2394 126),Z5746,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,(R Z6500 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u30 Z666 30),(R Z4865 u12 12),Z7799,(R u30 Z666 30)⟩,⟨(R u65 Z1694 65),Z5491,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),Z5856,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3756,(R Z6721 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u107 107),Z6897,(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R Z5001 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,(R Z5591 u100 100),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z6132 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4520 u107 107),Z7154,(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5360 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R (R Z5663 u100 100) u107 107),Z2213,Z2213⟩,⟨Z3337,(R Z6360 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z518 u12 12),(R Z4806 u12 12),Z7561,(R Z518 u12 12)⟩,⟨Z1464,(R Z5429 u93 93),Z1464,Z1464⟩,⟨Z2430,Z5777,Z2430,Z2430⟩,⟨Z3579,(R Z6542 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R Z4891 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z5510 u93 93),Z1729,Z1729⟩,⟨(R u116 Z2703 116),Z5962,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3801,Z6747,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,Z6952,(R u65 Z69 65)⟩,⟨Z1034,Z5055,Z1034,Z1034⟩,⟨(R u104 Z2070 104),(R Z5608 u107 107),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3030 57),(R Z6192 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4600 u107 107),(R Z7240 u88 88),(R u7 Z342 7)⟩,⟨Z1355,(R Z5378 u117 117),Z1355,Z1355⟩,⟨Z2287,(R Z5680 u100 100),Z2287,Z2287⟩,⟨Z3384,(R Z6406 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z588,(R (R Z4825 u12 12) u93 93),Z7611,Z588⟩,⟨Z1577,(R (R Z5445 u100 100) u107 107),Z1577,Z1577⟩,⟨(R u104 Z2491 104),(R (R Z5803 u107 107) u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3649,Z6592,Z3649,Z3649⟩⟩,⟨⟨(R Z780 u12 12),Z4947,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z5526 u93 93) u100 100),Z1765,Z1765⟩,⟨(R u126 (R u86 Z2818 86) 126),Z5994,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,⟨Z3833,(R (R Z6783 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4390 u93 93),Z7039,(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5328 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5624 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3117 116),(R Z6256 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R Z7300 u80 80),(R u65 Z430 65)⟩,⟨Z1386,Z5396,Z1386,Z1386⟩,⟨Z2332,(R (R Z5703 u100 100) u117 117),Z2332,Z2332⟩,⟨Z3443,Z6448,Z3443,Z3443⟩⟩,⟨⟨Z629,(R (R Z4842 u12 12) u100 100),(R Z7737 u28 28),Z629⟩,⟨Z1614,(R Z5469 u117 117),Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5828 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3710,Z6652,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4967 u93 93) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5554 u93 93) u107 107),Z1822,Z1822⟩,⟨Z2850,Z6040,Z2850,Z2850⟩,⟨Z3880,(R Z6818 u88 88),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R Z6833 u88 88),(R u1 Z7 1)⟩,⟨Z864,(R Z4972 u93 93),Z864,Z864⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5561 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6052,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4418 u93 93),Z7060,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5333 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5633,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6272,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4741 u12 12),(R Z7402 u80 80),(R Z461 u12 12)⟩,⟨Z1392,Z5401,Z1392,Z1392⟩,⟨Z2345,(R Z5713 u117 117),Z2345,Z2345⟩,⟨Z3469,Z6464,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4848 u12 12) u100 100),(R Z7747 u28 28),(R Z650 u93 93)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5475 u107 107),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2626,(R Z5834 u117 117),Z2626,Z2626⟩,⟨Z3722,Z6672,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4018 u12 12),Z6885,(R u65 Z26 65)⟩,⟨(R u86 Z908 86),Z4989,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1931,(R Z5578 u93 93),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6102,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u86 Z290 86),Z4462,(R Z7129 u28 28),(R u86 Z290 86)⟩,⟨(R Z1207 u20 20),Z5349,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2194,Z5651,Z2194,Z2194⟩,⟨(R Z3261 u128 128),(R Z6324 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z486,(R Z4792 u12 12),(R Z7464 u80 80),Z486⟩,⟨(R u84 Z1435 84),(R Z5418 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,(R Z5755 u107 107),Z2407,Z2407⟩,⟨Z3521,(R Z6512 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4872 u12 12) u107 107) u117 117),Z7827,(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z5864 u117 117),Z2656,Z2656⟩,⟨Z3762,Z6730,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,Z6910,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z5018,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1963 104),(R Z5596 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2964 121),Z6148,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4555 u107 107),Z7180,(R u71 Z325 71)⟩,⟨(R u30 Z1305 30),Z5366,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2247,(R (R Z5668 u100 100) u117 117),Z2247,Z2247⟩,⟨Z3353,Z6372,Z3353,Z3353⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4813 u12 12) u93 93),(R Z7584 u88 88),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5434 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2451 u103 103),(R Z5784 u117 117),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3611,(R Z6556 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R Z4903 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5515 u93 93),Z1744,Z1744⟩,⟨Z2731,(R Z5972 u80 80),Z2731,Z2731⟩,⟨Z3818,(R Z6753 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4300 u117 117),Z6968,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5317,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5613 u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z3045 121),Z6206,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4631,(R Z7256 u28 28),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5384 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2294 u100 100),(R Z5686 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3412,Z6416,Z3412,Z3412⟩⟩,⟨⟨(R Z597 u80 80),(R Z4830 u12 12),(R (R Z7693 u28 28) u88 88),(R Z597 u80 80)⟩,⟨Z1597,(R (R Z5450 u100 100) u117 117),Z1597,Z1597⟩,⟨(R u57 Z2516 57),(R Z5810 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,Z6614,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z819 1),(R Z4952 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R (R Z5531 u93 93) u100 100),Z1773,Z1773⟩,⟨Z2829,Z6006,Z2829,Z2829⟩,⟨Z3854,(R Z6790 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3939 u107 107),(R Z6841 u28 28),(R u1 Z14 1)⟩,⟨(R u86 (R u84 Z891 84) 86),(R Z4976 u93 93),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1888,(R Z5565 u93 93),Z1888,Z1888⟩,⟨Z2878,(R Z6062 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4423 u100 100),(R Z7079 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5337 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z5637,Z2166,Z2166⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6296 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z472,(R Z4746 u12 12),(R Z7415 u80 80),Z472⟩,⟨Z1423,Z5405,Z1423,Z1423⟩,⟨(R u126 Z2382 126),Z5730,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,Z6480,Z3488,Z3488⟩⟩,⟨⟨Z654,(R Z4853 u12 12),(R Z7753 u28 28),Z654⟩,⟨(R u1 Z1666 1),(R Z5479 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z5841,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,Z6708,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4031 u12 12),Z6889,(R u65 Z30 65)⟩,⟨Z928,(R (R Z4993 u100 100) u107 107),Z928,Z928⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5583 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6114,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4478 u100 100) u107 107),Z7141,(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R Z5353 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R Z5656 u100 100),Z2202,Z2202⟩,⟨Z3320,(R Z6340 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z490,(R Z4796 u12 12),(R Z7491 u28 28),Z490⟩,⟨Z1439,(R (R Z5422 u93 93) u107 107),Z1439,Z1439⟩,⟨Z2413,(R Z5760 u107 107),Z2413,Z2413⟩,⟨Z3545,(R Z6524 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z4876 u12 12),Z705,Z705⟩,⟨Z1714,(R Z5503 u117 117),Z1714,Z1714⟩,⟨Z2665,(R Z5869 u117 117),Z2665,Z2665⟩,⟨Z3778,(R Z6737 u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4263,(R Z6933 u80 80),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5033,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6176 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4571,(R Z7195 u80 80),(R (R u71 Z333 71) u103 103)⟩,⟨Z1328,Z5370,Z1328,Z1328⟩,⟨Z2254,(R (R Z5672 u100 100) u107 107),Z2254,Z2254⟩,⟨Z3372,Z6380,Z3372,Z3372⟩⟩,⟨⟨Z575,(R (R (R Z4817 u12 12) u93 93) u107 107),(R Z7591 u28 28),Z575⟩,⟨Z1554,Z5438,Z1554,Z1554⟩,⟨Z2461,Z5788,Z2461,Z2461⟩,⟨Z3635,(R Z6568 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),(R Z4940 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5519 u93 93),Z1757,Z1757⟩,⟨(R (R Z2743 u54 54) u61 61),Z5980,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3824,Z6758,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4319,(R Z6994 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),Z5321,(R (R (R u86 Z1123 86) u88 88) u94 94),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨(R u57 Z2086 57),(R Z5617 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),Z6224,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4655,Z7269,(R u65 Z415 65)⟩,⟨Z1373,(R Z5388 u107 107),Z1373,Z1373⟩,⟨Z2313,(R Z5692 u100 100),Z2313,Z2313⟩,⟨Z3422,Z6424,Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R Z4834 u12 12) u117 117),(R Z7708 u88 88),Z609⟩,⟨(R Z1602 u93 93),Z5454,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2547 121),(R Z5814 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,Z6628,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z827 1),Z4956,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,(R (R Z5542 u93 93) u107 107),Z1790,Z1790⟩,⟨Z2834,Z6018,Z2834,Z2834⟩,⟨Z3861,(R Z6807 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3967,Z6852,(R u1 Z18 1)⟩,⟨Z899,Z4980,Z899,Z899⟩,⟨Z1897,(R Z5570 u93 93),Z1897,Z1897⟩,⟨(R u104 Z2907 104),Z6074,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z247,Z4431,(R Z7097 u28 28),Z247⟩,⟨(R u71 Z1174 71),Z5341,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5641,Z2177,Z2177⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6306 u80 80) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z478,(R Z4750 u12 12),(R (R Z7436 u80 80) u88 88),Z478⟩,⟨Z1427,Z5409,Z1427,Z1427⟩,⟨(R u126 Z2390 126),Z5742,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,(R (R Z6494 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u30 Z660 30),(R Z4862 u12 12),Z7769,(R u30 Z660 30)⟩,⟨(R u1 Z1675 1),Z5487,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2644 116),Z5852,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3739,(R Z6716 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4057,Z6893,(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z4998 u100 100) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1953 104),(R Z5588 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2956 121),(R Z6126 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4495 u100 100),Z7149,(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z5357 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,(R Z5660 u100 100),Z2209,Z2209⟩,⟨Z3325,Z6352,Z3325,Z3325⟩⟩,⟨⟨Z509,(R (R Z4801 u12 12) u100 100),(R Z7530 u28 28),Z509⟩,⟨(R u30 Z1455 30),(R Z5426 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2425,Z5771,Z2425,Z2425⟩,⟨Z3550,(R Z6536 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R Z4887 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5507,Z1724,Z1724⟩,⟨(R u116 Z2697 116),Z5956,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3786,Z6742,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4271,(R Z6940 u80 80),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5050,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1995 7),Z5605,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6184,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4592 u107 107),Z7219,(R u7 Z337 7)⟩,⟨(R Z1339 u94 94),Z5375,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2280,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2280,Z2280⟩,⟨Z3378,Z6398,Z3378,Z3378⟩⟩,⟨⟨Z582,(R (R (R Z4822 u12 12) u93 93) u117 117),Z7601,Z582⟩,⟨Z1564,Z5442,Z1564,Z1564⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5796 u107 107),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3644,Z6580,Z3644,Z3644⟩⟩,⟨⟨Z774,Z4944,Z774,Z774⟩,⟨(R Z1761 u100 100),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z5988 u88 88),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,⟨Z3828,Z6775,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4374 u93 93) u100 100),Z7018,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u94 94),Z5325,(R (R (R u86 Z1128 86) u88 88) u94 94),(R (R (R u86 Z1128 86) u88 88) u94 94)⟩,⟨(R u121 Z2117 121),(R (R Z5621 u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6244,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4699,Z7277,(R u65 Z424 65)⟩,⟨Z1379,(R Z5393 u117 117),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5696 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,Z6438,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z4838 u12 12) u100 100),(R Z7729 u88 88),Z621⟩,⟨Z1606,(R Z5464 u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5821,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3677,Z6642,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),(R Z4962 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5550 u93 93),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2840,Z6030,Z2840,Z2840⟩,⟨Z3866,Z6812,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u12 12) u93 93),Z6866,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4985,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5574 u93 93),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z2940 57),Z6090,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z272 u22 22),Z4449,Z7106,(R Z272 u22 22)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5345,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2186,Z5645,Z2186,Z2186⟩,⟨Z3257,(R Z6316 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z482,(R Z4788 u12 12),(R (R Z7446 u28 28) u80 80),Z482⟩,⟨(R u84 Z1431 84),(R Z5413 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z5747 u117 117),Z2401,Z2401⟩,⟨Z3505,(R Z6502 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4866 u12 12),Z7800,Z683⟩,⟨(R u65 Z1695 65),Z5492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),(R Z5857 u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3757,Z6723,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,Z6898,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R Z5003 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,(R Z5592 u100 100),Z1959,Z1959⟩,⟨(R u121 Z2960 121),Z6134,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4530,Z7155,(R u71 Z319 71)⟩,⟨(R Z1282 u93 93),(R Z5361 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2242,(R Z5664 u100 100),Z2242,Z2242⟩,⟨Z3339,(R Z6362 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z519,(R Z4807 u12 12),(R Z7568 u28 28),Z519⟩,⟨(R Z1473 u61 61),(R Z5430 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2431,(R Z5779 u117 117),Z2431,Z2431⟩,⟨Z3591,(R Z6544 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4894 u12 12) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R Z5511 u93 93),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5964,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3803,Z6748,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4295,(R Z6961 u28 28),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z5313 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2071 104),Z5609,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3031 57),(R Z6194 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4603 u107 107),(R Z7249 u28 28),(R u71 Z361 71)⟩,⟨Z1358,Z5379,Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5681 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3385,(R Z6408 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4826 u12 12) u100 100),Z7614,(R Z593 u80 80)⟩,⟨Z1578,(R Z5446 u100 100),Z1578,Z1578⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5804 u107 107),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3651,Z6600,Z3651,Z3651⟩⟩,⟨⟨(R Z783 u12 12),(R Z4948 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1767,(R (R Z5527 u93 93) u100 100),Z1767,Z1767⟩,⟨Z2825,Z5996,Z2825,Z2825⟩,⟨Z3835,(R Z6784 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4399 u93 93),Z7040,(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),(R Z5329 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z5626,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u128 128),Z6260,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4735 u12 12),(R Z7322 u28 28),(R u65 Z431 65)⟩,⟨Z1388,Z5397,Z1388,Z1388⟩,⟨Z2334,(R (R Z5704 u100 100) u117 117),Z2334,Z2334⟩,⟨Z3445,(R Z6452 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z632,(R (R Z4843 u12 12) u100 100),(R Z7740 u28 28),Z632⟩,⟨(R u30 Z1620 30),Z5470,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u116 Z2598 116),Z5829,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3712,Z6658,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z853 65),(R Z4968 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1827,Z1827⟩,⟨Z2856,(R Z6042 u80 80),Z2856,Z2856⟩,⟨Z3881,Z6823,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36309 ok36309)
