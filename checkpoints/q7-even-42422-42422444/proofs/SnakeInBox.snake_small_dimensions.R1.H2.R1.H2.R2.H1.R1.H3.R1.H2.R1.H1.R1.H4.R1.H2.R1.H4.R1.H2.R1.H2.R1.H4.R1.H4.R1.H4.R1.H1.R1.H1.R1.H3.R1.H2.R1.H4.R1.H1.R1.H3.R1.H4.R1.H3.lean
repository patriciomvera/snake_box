import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s17358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100063611977782) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 7674737338654227218470) (lf 15637880999) (lf 15637880999)) (lf 1558297154224275482) (lf 9060286475)) (node (node (lf 1400971) (lf 125352782102600) (lf 1400971) (lf 1400971)) (lf 1450157) (lf 1621353597059760200) (lf 9060483144)) (node (node (lf 10403111059) (lf 8560036922513145774088) (lf 10403111059) (lf 10403111059)) (lf 69823216672799) (lf 3187075) (lf 981870486714056732)) (node (node (lf 12819095703) (lf 1044936278015803404) (lf 12819095703) (lf 12819095703)) (lf 14698504387) (lf 3522875) (lf 94566456492076))) (node (node (node (lf 1204359) (lf 125351037042746) (lf 1204359) (lf 1204359)) (node (lf 1044936280432214152) (lf 1044939579503476798) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 122610177917086) (lf 981879282806915079)) (node (node (lf 139275) (lf 8456700000) (lf 139275) (lf 139275)) (lf 1482805) (lf 630829) (lf 126453166162016)) (node (node (lf 3691241495) (lf 7231979435594699227144) (lf 3691241495) (lf 3691241495)) (lf 13356277955) (lf 3326221) (lf 8412697168098940895260)) (node (node (lf 2617548835) (lf 7674584206371291693076) (lf 2617548835) (lf 2617548835)) (lf 1695823) (lf 3342663) (lf 98962489475124))) (node (node (node (lf 4630683653) (lf 8456699962) (lf 4630683653) (lf 4630683653)) (node (lf 96768634470564) (lf 7674737355146901635140) (lf 96768634470564) (lf 96768634470564)) (lf 13134550210374361710628) (lf 100059450884107)) (node (node (lf 1302663) (lf 7453151213295266594824) (lf 1302663) (lf 1302663)) (lf 11437512784544503578646) (lf 1908945) (lf 774704901707366428)) (node (node (lf 120407060603027) (lf 8191291192222633558024) (lf 120407060603027) (lf 120407060603027)) (lf 15369543813) (lf 3293467) (lf 819749696624312364)) (node (node (lf 55528894341157) (lf 8781695095570539806740) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 3490145) (lf 8412697181293080428596))) (node (node (node (lf 581639) (lf 119855223881792) (lf 581639) (lf 581639)) (lf 11879702695) (lf 131407143526567) (lf 6442926091)) (node (node (lf 663569) (lf 7231817306008113594376) (lf 663569) (lf 663569)) (lf 9076626847213796245654) (lf 8121147447) (lf 810733702887145500)) (node (node (lf 86321998758028) (lf 7674512144379207122956) (lf 86321998758028) (lf 86321998758028)) (lf 57729796874311) (lf 3178801) (lf 1035922479140831276)) (node (node (lf 56628540137507) (lf 828753601907441700) (lf 56628540137507) (lf 56628540137507)) (lf 6107586627) (lf 3375481) (lf 100063611666486)))) (node (node (node (node (lf 155659) (lf 100064014827574) (lf 155659) (lf 155659)) (node (lf 12416491657) (lf 8560145027595900534826) (lf 12416491657) (lf 12416491657)) (lf 14899962058) (lf 85770967449628)) (node (node (lf 81000833945388945089052676) (lf 112158239883340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3691421747) (lf 1908967) (lf 9329115208)) (node (node (lf 1220629) (lf 7231916385199915925512) (lf 1220629) (lf 1220629)) (lf 12819284126) (lf 3318163) (lf 85770363207708)) (node (node (lf 4362330141) (lf 8560199054298754662412) (lf 4362330141) (lf 4362330141)) (lf 44535388921869) (lf 3408193) (lf 819754094670823476))) (node (node (node (lf 1335443) (lf 1026932871938015290) (lf 1335443) (lf 1335443)) (node (lf 10994520702000933650442) (lf 1044942878038360132) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 15504023779) (lf 94566053412875)) (node (node (lf 647179) (lf 5682227753418909384712) (lf 647179) (lf 647179)) (lf 101716973740181) (lf 1648378493358686254) (lf 9060728928)) (node (node (lf 819742003734659206) (lf 8560145008904202862600) (lf 819742003734659206) (lf 819742003734659206)) (lf 15235375299) (lf 3260687) (lf 8486529180390187106332)) (node (node (lf 11208532131) (lf 8781397857995132813332) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 3342667) (lf 98964502741044))) (node (node (node (lf 11074084997) (lf 125351037042752) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 127558718603428) (lf 918834384642424843)) (node (node (lf 1695903) (lf 8781316786604770230280) (lf 1695903) (lf 1695903)) (lf 101717107957927) (lf 130857454665904) (lf 8043555121041219354652)) (node (node (lf 981871590655615114) (lf 8781695088973470040072) (lf 981871590655615114) (lf 981871590655615114)) (lf 56630151028807) (lf 3195173) (lf 94562832302124)) (node (node (lf 12148056227) (lf 855785094336987158) (lf 12148056227) (lf 12148056227)) (lf 16040845519) (lf 3228009) (lf 1026919677798645812))) (node (node (node (lf 1630343) (lf 1035953265466703936) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 131407143297191) (lf 8053538827)) (node (node (lf 14026940557) (lf 6125057697579801018376) (lf 14026940557) (lf 14026940557)) (lf 12416630964) (lf 2023655) (lf 819740898920677404)) (node (node (lf 253975) (lf 828747003226963980) (lf 253975) (lf 253975)) (lf 44535120437257) (lf 3309873) (lf 94564443029548)) (node (node (lf 88859811120685952352403462) (lf 828755801064947750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 2023647) (lf 3473785) (lf 100062001102902)))) (node (node (node (node (lf 548883) (lf 6442975290) (lf 548883) (lf 548883)) (node (lf 15637881009) (lf 8560145030894435418160) (lf 15637881009) (lf 15637881009)) (lf 1826911) (lf 1035913685531148316)) (node (node (lf 112711552868493) (lf 112158642733132) (lf 112711552868493) (lf 112711552868493)) (lf 3959840803) (lf 16040681643) (lf 1035940071326973963)) (node (node (lf 10537312403) (lf 8781442887394336833544) (lf 10537312403) (lf 10537312403)) (lf 4362592305) (lf 3547567) (lf 1026906483658915868)) (node (node (lf 6509797393) (lf 7305586274501646270484) (lf 6509797393) (lf 6509797393)) (lf 12248998395249496195084) (lf 3178821) (lf 98960878813236))) (node (node (node (lf 872488965) (lf 119854821228602) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1071965575314260038) (lf 26941055131685) (lf 26941055131685)) (lf 1892579) (lf 98960341893131)) (node (node (lf 1187979) (lf 5534689829625983565832) (lf 1187979) (lf 1187979)) (lf 99517749035156) (lf 1958095) (lf 125353654681700)) (node (node (lf 172041) (lf 8191237149027105013768) (lf 172041) (lf 172041)) (lf 11953832472922519257092) (lf 3227927) (lf 810742495222071340)) (node (node (lf 11476983971) (lf 936849887495585812) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 3244369) (lf 1026919677798449204))) (node (node (node (lf 13221601413) (lf 981896874993221696) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 61029942616103) (lf 100064887291958)) (node (node (lf 1140957193) (lf 828744803935240200) (lf 1140957193) (lf 1140957193)) (lf 101717107859607) (lf 679987) (lf 774704906270769180)) (node (node (lf 1946378261) (lf 6124985642184786214924) (lf 1946378261) (lf 1946378261)) (lf 12027736546106405347334) (lf 3227943) (lf 1026915279751823404)) (node (node (lf 11611185285) (lf 7305793441184017317910) (lf 11611185285) (lf 11611185285)) (lf 53331750363153) (lf 3260783) (lf 1026919679543509044))) (node (node (node (lf 9740205138888510980100) (lf 126452293746752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040583343) (lf 8781695141208057757862) (lf 112159246352448)) (node (node (lf 936845489248239752) (lf 8781388844198808289288) (lf 936845489248239752) (lf 936845489248239752)) (lf 1414164371814563866) (lf 206716307161192) (lf 85766202408988)) (node (node (lf 4228112411) (lf 8560027917512914272268) (lf 4228112411) (lf 4228112411)) (lf 99739700883462732043010058) (lf 3522869) (lf 918828888426643500)) (node (node (lf 8486322024707295297670) (lf 891813892429758502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 2023575) (lf 3219847) (lf 100064014368822)))) (node (node (node (node (lf 1138821) (lf 8456241210) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 8560226095687728234544) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 12913153249393756454942) (lf 94562295316491)) (node (node (lf 6346382602072256233604) (lf 1035953265466703968) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12148170899) (lf 15973564586) (lf 125353386082400)) (node (node (lf 12147990677) (lf 936849886690279432) (lf 12147990677) (lf 12147990677)) (lf 5033730115) (lf 3326217) (lf 8412634117704157593628)) (node (node (lf 794689) (lf 828747003763834900) (lf 794689) (lf 794689)) (lf 114362968260804) (lf 3211591) (lf 98964502691892))) (node (node (node (lf 1409392645) (lf 8456503354) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 8560172060188781084734) (lf 3288703013) (lf 3288703013)) (lf 6778806309) (lf 1026919677798285323)) (node (node (lf 1695889) (lf 6493920521460625080328) (lf 1695889) (lf 1695889)) (lf 34638307581975) (lf 16040927409) (lf 126453166309478)) (node (node (lf 85231410240267290920763402) (lf 8191246156226359771144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15369543875) (lf 3490073) (lf 8412526040109193527340)) (node (node (lf 15235113123) (lf 7674755343157132083220) (lf 15235113123) (lf 15235113123)) (lf 14027448519) (lf 3162463) (lf 8412634130898297126964))) (node (node (node (lf 1105927) (lf 112158642372672) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 108203214755541699262988326) (lf 119852807700491)) (node (node (lf 139273) (lf 7674521149379438624776) (lf 139273) (lf 139273)) (lf 135802505322647) (lf 1859763) (lf 7527082315773431414812)) (node (node (lf 86322065875085) (lf 7010429357724455305228) (lf 86322065875085) (lf 86322065875085)) (lf 1035941177349128326) (lf 3162411) (lf 918828887084367916)) (node (node (lf 15369281669) (lf 8560181045397803286550) (lf 15369281669) (lf 15369281669)) (lf 12396644407632502259728) (lf 3482023) (lf 918834384642457654))) (node (node (node (lf 352267) (lf 126450683084872) (lf 352267) (lf 352267)) (lf 1369121227842879504) (lf 66527500755045) (lf 126452897726528)) (node (node (lf 1812127763) (lf 7305658325498614562824) (lf 1812127763) (lf 1812127763)) (lf 69823350956087) (lf 1720444884563640414) (lf 1026906483658801180)) (node (node (lf 6375858207) (lf 8560081960708442816524) (lf 6375858207) (lf 6375858207)) (lf 13893214411) (lf 3522871) (lf 918828890439909420)) (node (node (lf 12416589991) (lf 1044936279760633894) (lf 12416589991) (lf 12416589991)) (lf 135254830006422) (lf 3408255) (lf 918834385984782390))))) (node (node (node (node (node (lf 90117) (lf 100064014630966) (lf 90117) (lf 90117)) (node (lf 15637733513) (lf 8560081977201117233194) (lf 15637733513) (lf 15637733513)) (lf 1558297154224209946) (lf 9060483083)) (node (node (lf 1663115) (lf 126452293746760) (lf 1663115) (lf 1663115)) (lf 11879686289) (lf 13282196222757368004680) (lf 125351037042699)) (node (node (lf 12013723795) (lf 8781397851398063046664) (lf 12013723795) (lf 12013723795)) (lf 96111964126363120197550110) (lf 3195139) (lf 85768349941788)) (node (node (lf 14966579351) (lf 7305766414088694906892) (lf 14966579351) (lf 14966579351)) (lf 8043708269824413548682) (lf 3309887) (lf 1026915281496997932))) (node (node (node (lf 1597575) (lf 8456306746) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 891820490707484740) (lf 1400875) (lf 1400875)) (lf 6510338129) (lf 94564442800139)) (node (node (lf 253969) (lf 125352782266468) (lf 253969) (lf 253969)) (lf 169328347856932) (lf 1957999) (lf 8053850119)) (node (node (lf 10256632915856606773254) (lf 7305766411889671651336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13624713411) (lf 3162383) (lf 1026906483659112476)) (node (node (lf 2885984291) (lf 828753600833699860) (lf 2885984291) (lf 2885984291)) (lf 5436465227) (lf 3162443) (lf 1026919677798383668))) (node (node (node (lf 4630814725) (lf 112155286896704) (lf 4630814725) (lf 4630814725)) (node (lf 96768634470540) (lf 8560181070686570725444) (lf 96768634470540) (lf 96768634470540)) (lf 125909316706469) (lf 100059853537291)) (node (node (lf 1433735) (lf 7674512142180183867400) (lf 1433735) (lf 1433735)) (lf 11437512780695877238806) (lf 1908913) (lf 774704902110019612)) (node (node (lf 120407194820755) (lf 8560226073697495678984) (lf 120407194820755) (lf 120407194820755)) (lf 1026932878448541828) (lf 3440925) (lf 8412535047308448284716)) (node (node (lf 55528894275589) (lf 828753600967917590) (lf 55528894275589) (lf 55528894275589)) (lf 16040714443) (lf 3514795) (lf 8486484157588052852788))) (node (node (node (lf 1122439) (lf 125351037239360) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 127008828350631) (lf 9328918586)) (node (node (lf 5436219409) (lf 7305604282303086018568) (lf 5436219409) (lf 5436219409)) (lf 9076653869361651826838) (lf 8523800679) (lf 810733703289798684)) (node (node (lf 10537304204) (lf 8191020978444014092300) (lf 10537304204) (lf 10537304204)) (lf 44535120453641) (lf 3211569) (lf 94566053576748)) (node (node (lf 10846928735012479320070) (lf 8560054952304818077732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1613973) (lf 3408249) (lf 100060390490166)))) (node (node (node (node (lf 286731) (lf 4832362554) (lf 286731) (lf 286731)) (node (lf 15637880997) (lf 8560226092389193351210) (lf 15637880997) (lf 15637880997)) (lf 14899962010) (lf 1026906486276390940)) (node (node (lf 81000834017446539126980612) (lf 112158642536524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 3959857203) (lf 1908965) (lf 9060728904)) (node (node (lf 29139004465171) (lf 7305703361494888349704) (lf 29139004465171) (lf 29139004465171)) (lf 12819218590) (lf 3350935) (lf 918820090991411228)) (node (node (lf 532509) (lf 8560226075896518934540) (lf 532509) (lf 532509)) (lf 42336231399437) (lf 3440961) (lf 8412535051706494795828))) (node (node (node (lf 1597587) (lf 112158239719482) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 1071964475802632260) (lf 11745468587) (lf 11745468587)) (lf 1876195) (lf 819754091852234763)) (node (node (lf 647199) (lf 7231754255613330292744) (lf 647199) (lf 647199)) (lf 99517816152213) (lf 13503584176538181550126) (lf 1035953267681312868)) (node (node (lf 188437) (lf 7305793433487435923464) (lf 188437) (lf 188437)) (lf 1017924579749298371) (lf 3293455) (lf 1026906485001322524)) (node (node (lf 11476967587) (lf 828755799856988180) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 3391821) (lf 918833285130944564))) (node (node (node (lf 13221568645) (lf 126450682888256) (lf 13221568645) (lf 13221568645)) (lf 3288719403) (lf 127558718357668) (lf 100062001020935)) (node (node (lf 1695919) (lf 5682272789415183171592) (lf 1695919) (lf 1695919)) (lf 101717107957911) (lf 974899) (lf 774704904257503260)) (node (node (lf 981870491076804746) (lf 5534689831825006821388) (lf 981870491076804746) (lf 981870491076804746)) (lf 12027628456416746422278) (lf 3227941) (lf 918828887084318764)) (node (node (lf 15369281699) (lf 882806692101259286) (lf 15369281699) (lf 15369281699)) (lf 1712209) (lf 3309929) (lf 1035926877187604532))) (node (node (node (lf 1122313) (lf 125352379449408) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 135805189808295) (lf 8456192011)) (node (node (lf 11879456905) (lf 7231862342004387381256) (lf 11879456905) (lf 11879456905)) (lf 34638576050203) (lf 16577781943) (lf 7527091322972686172188)) (node (node (lf 516127) (lf 7231817308207136849932) (lf 516127) (lf 516127)) (lf 57729259970569) (lf 3375413) (lf 1026915279751938092)) (node (node (lf 12282290339) (lf 828759099599880230) (lf 12282290339) (lf 12282290339)) (lf 1826967) (lf 3506553) (lf 1026920777310011446)))) (node (node (node (node (lf 548899) (lf 125351036977210) (lf 548899) (lf 548899)) (node (lf 15637815433) (lf 7305793455477668479024) (lf 15637815433) (lf 15637815433)) (lf 69825498701915) (lf 85769960259595)) (node (node (lf 95118293049477) (lf 119855223930970) (lf 95118293049477) (lf 95118293049477)) (lf 3959840787) (lf 15235375275) (lf 112158239719435)) (node (node (lf 12147925139) (lf 855785093397463048) (lf 12147925139) (lf 12147925139)) (lf 175926223028272) (lf 3383707) (lf 85769960620060)) (node (node (lf 6510092317) (lf 7674521155976508391444) (lf 6510092317) (lf 6510092317)) (lf 114912724082885) (lf 3195205) (lf 98962489425972))) (node (node (node (lf 1409359877) (lf 125351037239354) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1044949475108126800) (lf 26941055131661) (lf 26941055131661)) (lf 1859779) (lf 98965106786356)) (node (node (lf 1187975) (lf 5682263782215928414216) (lf 1187975) (lf 1187975)) (lf 101167217803412) (lf 1958063) (lf 125352782102539)) (node (node (lf 153933104447496) (lf 8560172030501967134728) (lf 153933104447496) (lf 153933104447496)) (lf 97926681079912863791333380) (lf 3277079) (lf 810742495758942252)) (node (node (lf 12013854883) (lf 999900282278887444) (lf 12013854883) (lf 12013854883)) (lf 7449731143) (lf 3260753) (lf 98964502806580))) (node (node (node (lf 11074183301) (lf 112156629106752) (lf 11074183301) (lf 11074183301)) (lf 3154468903) (lf 57731273252903) (lf 4295442443)) (node (node (lf 139277) (lf 7231799291609604079624) (lf 139277) (lf 139277)) (lf 105015642841239) (lf 1666396739890462770) (lf 6715425576528734748700)) (node (node (lf 1946378253) (lf 6272559594774731063308) (lf 1946378253) (lf 1946378253)) (lf 12027736546106338197510) (lf 3260711) (lf 94566053527596)) (node (node (lf 15369347237) (lf 7674728322658879438870) (lf 15369347237) (lf 15369347237)) (lf 101553310987325458780586000) (lf 3285391) (lf 1035926878798266420))) (node (node (node (lf 79174032212100) (lf 8456699968) (lf 79174032212100) (lf 79174032212100)) (lf 1450033) (lf 9076843046387410583718) (lf 9060483136)) (node (node (lf 1204243) (lf 6494001586253917896712) (lf 1204243) (lf 1204243)) (lf 1414162721943142426) (lf 25233924214) (lf 85766739279900)) (node (node (lf 6375596059) (lf 828753600296828940) (lf 6375596059) (lf 6375596059)) (lf 12175202411205714526218) (lf 3359031) (lf 8412634126500250615852)) (node (node (lf 11879637157) (lf 909828290939273254) (lf 11879637157) (lf 11879637157)) (lf 14966907031) (lf 3416479) (lf 918834384642572342)))) (node (node (node (node (lf 1204357) (lf 112155286896698) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 882809992917844030) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 105785658228184424664121374) (lf 94567328645164)) (node (node (lf 7526974222789667537028) (lf 125352379449440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12282388643) (lf 15168258218) (lf 125353654517856)) (node (node (lf 12147925125) (lf 999900281473581064) (lf 12147925125) (lf 12147925125)) (lf 5033746499) (lf 3178765) (lf 918820093944234012)) (node (node (lf 6510092305) (lf 7231817312605183361044) (lf 6510092305) (lf 6510092305)) (lf 114362968260748) (lf 3227975) (lf 98960878862388))) (node (node (node (lf 2483134469) (lf 125352379449402) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 7674737351848366751806) (lf 97318390292645) (lf 97318390292645)) (lf 7047258149) (lf 1035926877187244043)) (node (node (lf 1302667) (lf 828743704423596040) (lf 1302667) (lf 1302667)) (lf 65424633159703) (lf 1958097) (lf 126452293746699)) (node (node (lf 85232590831888008332066826) (lf 8560181037701221892104) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 15369609413) (lf 3195163) (lf 810742499382820908)) (node (node (lf 8338730055520019054755) (lf 8560199058696801173524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14966989007) (lf 3277151) (lf 918833288083767348))) (node (node (node (lf 73735) (lf 119853210615872) (lf 73735) (lf 73735)) (lf 7449468967) (lf 128108608643239) (lf 119856096297018)) (node (node (lf 3288473609) (lf 8191029983444245594120) (lf 3288473609) (lf 3288473609)) (lf 7010591510958326464662) (lf 16510632114) (lf 8043591149838238384156)) (node (node (lf 86321998758028) (lf 7231790286609372577804) (lf 86321998758028) (lf 86321998758028)) (lf 44535120453701) (lf 3195179) (lf 981879282807078956)) (node (node (lf 125906229436549) (lf 8560226081394077073430) (lf 125906229436549) (lf 125906229436549)) (lf 14027448525) (lf 3359091) (lf 100062001053750))) (node (node (node (lf 614411) (lf 8053850184) (lf 614411) (lf 614411)) (lf 11215908654132681342992) (lf 57731273498697) (lf 126450682822667)) (node (node (lf 10134659219) (lf 7453232278088559411208) (lf 10134659219) (lf 10134659219)) (lf 69823216705591) (lf 1720444884563640382) (lf 85769960505372)) (node (node (lf 10671579287) (lf 855785093665898508) (lf 10671579287) (lf 10671579287)) (lf 13758980291) (lf 3359035) (lf 981879284820557868)) (node (node (lf 11879637129) (lf 1071957877524906022) (lf 11879637129) (lf 11879637129)) (lf 1794139) (lf 3441023) (lf 8486421108292781178934))))) (node (node (node (node (node (lf 286725) (lf 1026920779055136822) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 855785095679164458) (lf 12416589989) (lf 12416589989)) (lf 1558295504352788506) (lf 126452897726475)) (node (node (lf 42334217805837) (lf 981896877006602316) (lf 42334217805837) (lf 42334217805837)) (lf 1450129) (lf 15638257893) (lf 126450682888203)) (node (node (lf 12013756563) (lf 828759097586614280) (lf 12013756563) (lf 12013756563)) (lf 105015575691422) (lf 3227907) (lf 1026906483658850332)) (node (node (lf 14966841503) (lf 7674701295563557027852) (lf 14966841503) (lf 14966841503)) (lf 1679437) (lf 3350935) (lf 1035922480349102124))) (node (node (node (lf 1204363) (lf 981896874993221690) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 909834889216999492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 193520556818512) (lf 1026915282369413164)) (node (node (lf 647185) (lf 5460866824533992112136) (lf 647185) (lf 647185)) (lf 169328347856916) (lf 69826438291535) (lf 9060679776)) (node (node (lf 12282159251) (lf 7674701293364533772296) (lf 12282159251) (lf 12282159251)) (lf 15235326147) (lf 3211535) (lf 85769960816668)) (node (node (lf 2886000675) (lf 7674593213570546450452) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 3195211) (lf 1035926877187342388))) (node (node (node (lf 9463472261) (lf 119852807815232) (lf 9463472261) (lf 9463472261)) (node (lf 95119165653132) (lf 8560226106682844512324) (lf 95119165653132) (lf 95119165653132)) (lf 128108474179749) (lf 100064886784054)) (node (node (lf 1695879) (lf 8191020976244990836744) (lf 1695879) (lf 1695879)) (lf 11437512784544503480342) (lf 15638077617) (lf 774704902646890524)) (node (node (lf 711654513434574986) (lf 8781587002582412951560) (lf 711654513434574986) (lf 711654513434574986)) (lf 1630279) (lf 3277089) (lf 819749698637578284)) (node (node (lf 10773348923200854310916) (lf 7010555464011580047382) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14966972615) (lf 3391845) (lf 981883682867068980))) (node (node (node (lf 1237127) (lf 8053850176) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 135805726941383) (lf 125351036928011)) (node (node (lf 9731940489) (lf 7674539163777948139528) (lf 9731940489) (lf 9731940489)) (lf 9076653868811560468630) (lf 8523800631) (lf 819740897981153308)) (node (node (lf 1302559) (lf 8559955859918876213260) (lf 1302559) (lf 1302559)) (lf 57729259986953) (lf 3244337) (lf 94566456229932)) (node (node (lf 10847144907794593103878) (lf 8560081973902582349860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1605780) (lf 3424633) (lf 918834384642506806)))) (node (node (node (node (lf 548875) (lf 112155286831162) (lf 548875) (lf 548875)) (node (lf 15637717129) (lf 855785096081817648) (lf 15637717129) (lf 15637717129)) (lf 122060489179290) (lf 1035913685262712860)) (node (node (lf 81000834017453136398098442) (lf 1026932873683042380) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 3557187603) (lf 16040878283) (lf 112159246516300)) (node (node (lf 3557007381) (lf 7674638242969750470664) (lf 3557007381) (lf 3557007381)) (lf 105015575691422) (lf 3449251) (lf 981870486714122268)) (node (node (lf 794653) (lf 6124994653782087483412) (lf 794653) (lf 794653)) (lf 44535388872717) (lf 3522881) (lf 819754096684089396))) (node (node (node (lf 1597603) (lf 112158642372666) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 936857586492899398) (lf 783720904639398026) (lf 783720904639398026)) (lf 15369789635) (lf 98959939239947)) (node (node (lf 647215) (lf 7453115184498247565320) (lf 647215) (lf 647215)) (lf 101167217918116) (lf 13503584176538181550126) (lf 1035953265466703883)) (node (node (lf 1543675913) (lf 7453367386077380771848) (lf 1543675913) (lf 1543675913)) (lf 1613893) (lf 3326223) (lf 1026906485403975708)) (node (node (lf 12013838499) (lf 7674638249566820237332) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 3178833) (lf 981883680853655604))) (node (node (node (lf 10000375941) (lf 8053653568) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 1892455) (lf 1026920777309929483)) (node (node (lf 7600842271574581133446) (lf 6124994647185017716744) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 105015777091751) (lf 811091) (lf 8412490002516081475612)) (node (node (lf 981871590588432522) (lf 5682263784414951669772) (lf 981871590588432522) (lf 981871590588432522)) (lf 98531217785703672605851654) (lf 3162407) (lf 981879282807029804)) (node (node (lf 125906229436579) (lf 999900282413105174) (lf 125906229436579) (lf 125906229436579)) (lf 53331750412361) (lf 3162479) (lf 98964100350004))) (node (node (node (lf 4899020805) (lf 125352782102592) (lf 4899020805) (lf 4899020805)) (lf 12819226791) (lf 9076870068535266394310) (lf 9329164346)) (node (node (lf 14026940553) (lf 7305649318299359805448) (lf 14026940553) (lf 14026940553)) (lf 1414164371814629418) (lf 2023607) (lf 8412535038512355262492)) (node (node (lf 778271) (lf 7305604284502109274124) (lf 778271) (lf 778271)) (lf 57729796874249) (lf 3391797) (lf 1035922479140896812)) (node (node (lf 15503581351) (lf 855785095410728998) (lf 15503581351) (lf 15503581351)) (lf 2023623) (lf 3539321) (lf 1035927976698970166)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682822714) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 7674728336952530599984) (lf 15637880969) (lf 15637880969)) (lf 69825498701903) (lf 94561892663307)) (node (node (lf 112710479093893) (lf 8486529214475047567450) (lf 112710479093893) (lf 112710479093893)) (lf 12282405043) (lf 15973761226) (lf 1035947767908483083)) (node (node (lf 99516339626117) (lf 882806691161735176) (lf 99516339626117) (lf 99516339626117)) (lf 1597507) (lf 3178761) (lf 85770363273244)) (node (node (lf 532497) (lf 8191029990041315360788) (lf 532497) (lf 532497)) (lf 112713566560397) (lf 3342661) (lf 1026919677798334516))) (node (node (node (lf 2483101701) (lf 126450683084858) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 7305793463174249873470) (lf 24741897609229) (lf 24741897609229)) (lf 1859747) (lf 98962489376775)) (node (node (lf 1302673) (lf 6051198663690790535176) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 1958121) (lf 126452897874022)) (node (node (lf 1269787) (lf 8781532959386884407304) (lf 1269787) (lf 1269787)) (lf 11953940559313576148996) (lf 3293463) (lf 7527082324569524437036)) (node (node (lf 15235080355) (lf 8560145015501272629268) (lf 15235080355) (lf 15235080355)) (lf 7449862223) (lf 3342673) (lf 8043699249423435006004))) (node (node (node (lf 13221666949) (lf 1026932871938015296) (lf 13221666949) (lf 13221666949)) (lf 4228243499) (lf 61029808136231) (lf 9060286522)) (node (node (lf 3288473613) (lf 7305586267904576503816) (lf 3288473613) (lf 3288473613)) (lf 100617327796375) (lf 2023651) (lf 810733699129049116)) (node (node (lf 1946329101) (lf 6493920523659648335884) (lf 1946329101) (lf 1946329101)) (lf 13893165251) (lf 3309863) (lf 94566456180780)) (node (node (lf 12148056197) (lf 8560172038198548529174) (lf 12148056197) (lf 12148056197)) (lf 12396576851988690042896) (lf 3309935) (lf 98964503199796))) (node (node (node (lf 106507) (lf 119853210615880) (lf 106507) (lf 106507)) (lf 35737416622125) (lf 9076870068535266164902) (lf 125351036977159)) (node (node (lf 1812111379) (lf 828753600028393480) (lf 1812111379) (lf 1812111379)) (lf 35738356244535) (lf 25233924200) (lf 918820090991296540)) (node (node (lf 4228112407) (lf 7010510422517748121612) (lf 4228112407) (lf 4228112407)) (lf 12175256455500754599946) (lf 3408183) (lf 8486421102795223040044)) (node (node (lf 12416508069) (lf 936849888703545382) (lf 12416508069) (lf 12416508069)) (lf 16577716375) (lf 3359103) (lf 100062001168438)))) (node (node (node (node (lf 1335429) (lf 119852807815226) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 891817192172601406) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 12913288357932668928030) (lf 94562832187399)) (node (node (lf 7527046280383705464964) (lf 125352782102624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12282388627) (lf 827469) (lf 126452897726560)) (node (node (lf 810733704834072708) (lf 1044936277747367944) (lf 810733704834072708) (lf 810733704834072708)) (lf 5570617411) (lf 3195149) (lf 918820094346887196)) (node (node (lf 10625756967207314882576) (lf 7305604288900155785236) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 112713499443340) (lf 3260743) (lf 918833285130879028))) (node (node (node (lf 4630618117) (lf 125352782102586) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 8560181067388035842110) (lf 97318390292621) (lf 97318390292621)) (lf 57731139018789) (lf 98964099989515)) (node (node (lf 1433739) (lf 7010429355525432049672) (lf 1433739) (lf 1433739)) (lf 11437260579116744491030) (lf 1958065) (lf 6641602571436743295004)) (node (node (lf 85232590957989897410068490) (lf 8781541966586139164680) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13758931077) (lf 3244315) (lf 819749694074175532)) (node (node (lf 1351717) (lf 8560226080294565445652) (lf 1351717) (lf 1351717)) (lf 16040730831) (lf 3318163) (lf 918833288486420532))) (node (node (node (lf 188423) (lf 1026940568519524416) (lf 188423) (lf 188423)) (lf 7449600047) (lf 131407277777095) (lf 6442926087)) (node (node (lf 5435957257) (lf 8559964864919107715080) (lf 5435957257) (lf 5435957257)) (lf 9076653869361651925158) (lf 8523817079) (lf 810733701276532764)) (node (node (lf 10537353364) (lf 7305577262904345001996) (lf 10537353364) (lf 10537353364)) (lf 57729259987013) (lf 3244331) (lf 94564442964012)) (node (node (lf 8412526040113556504708) (lf 828753601236353050) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027432081) (lf 3391859) (lf 1026920777309962294))) (node (node (node (lf 1155211) (lf 8456503368) (lf 1155211) (lf 1155211)) (lf 1369129474381430800) (lf 66527500755017) (lf 8053587979)) (node (node (lf 10403094675) (lf 7674593206973476683784) (lf 10403094675) (lf 10403094675)) (lf 69823216705567) (lf 1720444884563509310) (lf 85770363158556)) (node (node (lf 12819095707) (lf 882806691430170636) (lf 12819095707) (lf 12819095707)) (lf 14698520779) (lf 3391803) (lf 1026915279752134700)) (node (node (lf 15637815463) (lf 7305793449980110340134) (lf 15637815463) (lf 15637815463)) (lf 52232909840411) (lf 3539327) (lf 918834387998048310))))) (node (node (node (node (node (lf 548869) (lf 1035927978309894198) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 1044936280029069354) (lf 11879620745) (lf 11879620745)) (lf 122610245001371) (lf 774704900767711239)) (node (node (lf 80999653353768227677749252) (lf 1026932871938179148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1466419) (lf 15638257893) (lf 9060679752)) (node (node (lf 801725406134829203) (lf 7010555456314998652936) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819284142) (lf 3252619) (lf 85769960554524)) (node (node (lf 999903581552459926) (lf 8560145011103226118156) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535388921925) (lf 3375425) (lf 819754092523339828))) (node (node (node (lf 1335435) (lf 112156629106746) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 936856486981271620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6913040483) (lf 1035922479140667403)) (node (node (lf 385035) (lf 5534653800828964536328) (lf 385035) (lf 385035)) (lf 169328347742228) (lf 69826438291503) (lf 8053850123)) (node (node (lf 12282224791) (lf 8191210127429340741640) (lf 12282224791) (lf 12282224791)) (lf 13624729795) (lf 3244303) (lf 85770363469852)) (node (node (lf 3422904355) (lf 8560036929110215540756) (lf 3422904355) (lf 3422904355)) (lf 6376005711) (lf 3293515) (lf 98964100087860))) (node (node (node (lf 10000343173) (lf 6443040832) (lf 10000343173) (lf 10000343173)) (node (lf 96768634421388) (lf 8560226107782356140102) (lf 96768634421388) (lf 96768634421388)) (lf 127558718603460) (lf 100064618414134)) (node (node (lf 1433759) (lf 8559955857719852957704) (lf 1433759) (lf 1433759)) (lf 105015777091763) (lf 1712305) (lf 7527046286976412385308)) (node (node (lf 8043492070650799079562) (lf 8781650052977196253192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 56629748359235) (lf 3326241) (lf 94562295431212)) (node (node (lf 11611185315) (lf 8560081966206000955414) (lf 11611185315) (lf 11611185315)) (lf 16040714439) (lf 3457383) (lf 981883683269722164))) (node (node (node (lf 1368199) (lf 8456503360) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 135805726941351) (lf 126450682773515)) (node (node (lf 11879456909) (lf 8191047997842755108872) (lf 11879456909) (lf 11879456909)) (lf 12416639157) (lf 7986798647) (lf 819740898383806492)) (node (node (lf 253979) (lf 8781316788803793485836) (lf 253979) (lf 253979)) (lf 57729796874309) (lf 3260721) (lf 918828887084433452)) (node (node (lf 10847144912193109417990) (lf 855785095276511268) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1827015) (lf 3449251) (lf 981884780365217846)))) (node (node (node (node (lf 286739) (lf 119852807749690) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 1044936280431722544) (lf 12416589961) (lf 12416589961)) (lf 14698496154) (lf 1035913683047514123)) (node (node (lf 95118293082253) (lf 1035940072937799756) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 16040878251) (lf 1026932874555457612)) (node (node (lf 99516339626131) (lf 8560081958509419560968) (lf 99516339626131) (lf 99516339626131)) (lf 105015575691422) (lf 3514795) (lf 85768350007324)) (node (node (lf 4362313745) (lf 828744804740546580) (lf 4362313745) (lf 4362313745)) (lf 5436448781) (lf 3547567) (lf 98960341942324))) (node (node (node (lf 7158066364012550996100) (lf 1026940568519524410) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1044943977549987910) (lf 1417261) (lf 1417261)) (lf 15369789603) (lf 98960341893127)) (node (node (lf 81605370723245044590002182) (lf 7674476113383164837896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 101167217918100) (lf 1958119) (lf 125352379449355)) (node (node (lf 188425) (lf 7674728314962298044424) (lf 188425) (lf 188425)) (lf 55530505183301) (lf 3211543) (lf 85770363666460)) (node (node (lf 15235063971) (lf 855785094202769428) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 3211601) (lf 98962489540660))) (node (node (node (lf 11074117765) (lf 8456306752) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 61029942616135) (lf 1035927978913873974)) (node (node (lf 1187857) (lf 6493929528659879837704) (lf 1187857) (lf 1187857)) (lf 105015777091735) (lf 811059) (lf 774704905868115996)) (node (node (lf 1286173) (lf 6051198665889813790732) (lf 1286173) (lf 1286173)) (lf 12027736542807803314182) (lf 3211559) (lf 94564442914860)) (node (node (lf 12148121765) (lf 8560145016600784257046) (lf 12148121765) (lf 12148121765)) (lf 53331750395977) (lf 3244399) (lf 98964503003188))) (node (node (node (lf 4899086345) (lf 126451891093568) (lf 4899086345) (lf 4899086345)) (lf 16040452263) (lf 9076870068535266394278) (lf 9060286528)) (node (node (lf 14027202705) (lf 7674584199774221926408) (lf 14027202705) (lf 14027202705)) (lf 1414164371814629402) (lf 206716307161192) (lf 819740902544556060)) (node (node (lf 2080595991) (lf 7674539165976971395084) (lf 2080595991) (lf 2080595991)) (lf 1663051) (lf 3424565) (lf 94566456295468)) (node (node (lf 15503646887) (lf 882806693175001126) (lf 15503646887) (lf 15503646887)) (lf 1630359) (lf 3187075) (lf 100063611715638)))) (node (node (node (node (lf 1106053) (lf 8053588026) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 7674737344151785357360) (lf 828759099600830600) (lf 828759099600830600)) (lf 69825498701855) (lf 94562295316487)) (node (node (lf 112711552966797) (lf 1026940569861783642) (lf 112711552966797) (lf 112711552966797)) (lf 12148170915) (lf 15973761194) (lf 125351037239303)) (node (node (lf 10537312389) (lf 891813890416492552) (lf 10537312389) (lf 10537312389)) (lf 4765294659) (lf 3227913) (lf 918820092333621276)) (node (node (lf 794641) (lf 8559964871516177481748) (lf 794641) (lf 794641)) (lf 114912724033677) (lf 3162439) (lf 1035926877187293236))) (node (node (node (lf 4630585349) (lf 8053850170) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7674728344649111994430) (lf 26941055082509) (lf 26941055082509)) (lf 1876069) (lf 98962489376779)) (node (node (lf 1433745) (lf 6124985639985762959368) (lf 1433745) (lf 1433745)) (lf 30239992635415) (lf 16040927441) (lf 126451891093515)) (node (node (lf 50031738724379) (lf 7674737322161552801800) (lf 50031738724379) (lf 50031738724379)) (lf 13758931139) (lf 3326231) (lf 810742497369554988)) (node (node (lf 12013887651) (lf 8560172037099036901396) (lf 12013887651) (lf 12013887651)) (lf 14027448523) (lf 3391835) (lf 918833286473154612))) (node (node (node (lf 13221798021) (lf 112158239719488) (lf 13221798021) (lf 13221798021)) (lf 7449468971) (lf 108203214782563847118798886) (lf 112155286781963)) (node (node (lf 5435957261) (lf 7453160220494521352200) (lf 5435957261) (lf 5435957261)) (lf 135802505322663) (lf 2023603) (lf 810733699665920028)) (node (node (lf 1279038238836817932) (lf 828743704692031500) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 15503843527) (lf 3326247) (lf 94562832351276)) (node (node (lf 15369412773) (lf 7674737329858134196246) (lf 15369412773) (lf 15369412773)) (lf 12396644407632502292496) (lf 3342703) (lf 100060390441014))) (node (node (node (lf 221195) (lf 125351037239368) (lf 221195) (lf 221195)) (lf 11215908654132681342992) (lf 1908841) (lf 125351036977163)) (node (node (lf 5570207763) (lf 7231871349203642138632) (lf 5570207763) (lf 5570207763)) (lf 69823350956091) (lf 69826438225983) (lf 85768349892636)) (node (node (lf 6375596055) (lf 8560054939110678544396) (lf 6375596055) (lf 6375596055)) (lf 120410416455883) (lf 3424567) (lf 918828890037256236)) (node (node (lf 11208532105) (lf 999900283486847014) (lf 11208532105) (lf 11208532105)) (lf 16577519767) (lf 3383707) (lf 100064014434358)))) (node (node (node (node (lf 1597573) (lf 6443040826) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 936853188446388286) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 14967070927) (lf 918828891312324652)) (node (node (lf 7527046286980775231620) (lf 126451891093600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 819754100241744018) (lf 827437) (lf 126450683084811)) (node (node (lf 3691175955) (lf 1071957875511640072) (lf 3691175955) (lf 3691175955)) (lf 6644359235) (lf 3244301) (lf 981870487116922908)) (node (node (lf 1335331) (lf 7674539170375017906196) (lf 1335331) (lf 1335331)) (lf 114362968211596) (lf 3293511) (lf 981883680853590068))) (node (node (node (lf 2483200005) (lf 126452293746746) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 8560226103384309628990) (lf 95119232770189) (lf 95119232770189)) (lf 6778560549) (lf 98964502642699)) (node (node (lf 1695883) (lf 7305577260705321746440) (lf 1695883) (lf 1695883)) (lf 11437512784544503578662) (lf 16040730801) (lf 6715389547731715719196)) (node (node (lf 87421711769747) (lf 7674755336560062316552) (lf 87421711769747) (lf 87421711769747)) (lf 125907840311429) (lf 3277083) (lf 819749694476828716)) (node (node (lf 55528894275619) (lf 8560289130689348747284) (lf 55528894275619) (lf 55528894275619)) (lf 13893198023) (lf 3440993) (lf 981883681256456244))) (node (node (node (lf 319495) (lf 119854821228608) (lf 319495) (lf 319495)) (lf 11879702699) (lf 131407143526599) (lf 9060483130)) (node (node (lf 401425) (lf 8781325793804024987656) (lf 401425) (lf 401425)) (lf 9076653869361651925142) (lf 8121147495) (lf 8412526031313100505116)) (node (node (lf 10537353356) (lf 7453151215494289850380) (lf 10537353356) (lf 10537353356)) (lf 40136939708425) (lf 3326251) (lf 1026915279751872556)) (node (node (lf 1368103) (lf 828755800259641370) (lf 1368103) (lf 1368103)) (lf 114912791199888) (lf 3252619) (lf 1035927976698921014))) (node (node (node (lf 1269899) (lf 125352379449416) (lf 1269899) (lf 1269899)) (lf 11879702701) (lf 66527500738633) (lf 9329164352)) (node (node (lf 12013707411) (lf 8191102041038283653128) (lf 12013707411) (lf 12013707411)) (lf 69823216672815) (lf 1720444884026638398) (lf 918820090991345692)) (node (node (lf 14966579355) (lf 909828289194442764) (lf 14966579355) (lf 14966579355)) (lf 13893198019) (lf 3440955) (lf 94566053838892)) (node (node (lf 12416508041) (lf 7674728331454972461094) (lf 12416508041) (lf 12416508041)) (lf 1558297154224275530) (lf 85770966892555) (lf 8412697182392592056374))))))
set_option maxRecDepth 524288 in
private def p17358 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c3e0f2801306990b6616c82d309b52c36215849a960f0a2c1764af9871a0222578c02d06852ba6126845114d729ac0f24ae580520772568c49b085610d40ee4abf835a0772556c51700e12aa6222821e953f170c5834a8d878e0332378c27106191576125855c8bef03a41cb809c8ab301e411881a30ab117be12585ee8be705cc2e145f1849608c42f7c1a30abb2afc113454b8a9615722f3c0d5007608dc2f3451d80620b8e06a851d010d0b6e16d84d705c5156612585588bcf01d455445df80ea1bc22edc05f1519176602f8a9e8baf1384568455384b6154a023c04700e5140603085008bab0e9c57245d380f62be22e6c25915e1172e1d68aac80e3016c03841e380be078a045c0750115089e03c8226827701dc09d413d80ee04f21a7c061069d0d36030834c810f01d4043437380f60dca1a5c06106950d4e030835286a301841a841e980be07a20f3c05f03cd048e02e812286e301ec1b8408980ea0222046c075011908a603c822886eb01ec1ba45778bce15da2d5c5f30b5500562ef80148b93177c2e4454b8bbe152a2e1c5ef15d1168e2f785cc8b1f17bc2d1458d8b1e16322c0c58f0b0117062e185c08b8f17642e344d38bee134a2c2c5850bad16d62c285b48b2b16142ca45bd8b7a17522ddc5bd0b95164e2e985ba8a8b174c2a245038be2140a2a4c5f10b2514162f8854889a7176c26940158a0a0052281c503002929d602f8a748273059c09c4a71810229c21c1c0830705027e03e809e813b01f404e41f180ce07c2116c081045906c604081b086b301a41ac412980ca04a204dc07d0135026603e8098828f01fc0a3414580fe05120a5c07f029529260338a48961709c456745598ab2089a549c065152504e603b80f502a204e2584c433005d2a96188824f04f909ee12780df04f5156e552855a808b0114072807284f70c4413d4b078b5a0f5a582c02100560d622c1c5bd0b0516a62c285a8960701d406a82370076021a564cac9045114a60258a5883cb017c0f240af8a5202ba580c05f05722a7a57fc0ef15fb0eec06646f18aaa022a372c6e505f21bc257dc07915412a062cb85148a4702bc540852295f30c6c1ba4a9f953e02ba53ac25314e92bde2cc85a58be21692579c08104be03322cdc05b015e148c2f7851500e20014546428385060332293c0af0a46149c2f785df0a2a166c579834a95eb019c13080cc95e305c403b8af095e7001c0384af181f22bbe15c8aa095db0e8c02d831b06c60d32296c52d015d2bae05785230bde14540384a638846298a559c05b15652ba629180ae951b2a340f245dd8be617742694ae7862209f2572c42307b12a7e54f81e6952b00540578a950a052b8e0d582428b4316142d045558aaa02ba292c525015d298e05783d914c6148a570c2630615089603c822495bf0bdc189457d8be615f256ec5b50b0a1482533c4dd09e116de2f985b68bcb179c2f2452b8a5602ba2c3c28b054915662ac8a6704ed15ee18985870af52b6e54182a295b30a2c15145718ae2163c56bc5ed14992b562b8858f0bda13ca569c28f05f60bba2fac5f70bea2a1a568c28b05de15ec2fb85e109e12b3e1de80cc959b0f24210450b81ca142a562c28b1589154e02f85290aa602bc25281e89597089c564c0af152a156a563c5ef0ab115462ef85508a2f177c28b4aa180ba02bc5508122958b0a8c0da82ee958717dc2bd45078aa2141c2e7c5cf09512b061518abd950613c228ecabd0a392afe2ad8abd954a09e2542ca8509e12aee06f8aaa957317c428e4ab78a9e2abe2f8855a953f2a7c2a84a9d80be2aba2aac5230bde146a2a6c0d5046e09e2285c07d008a0262284c5a1015e142c29645018a9a155428085090a2a167c54e4ab58a4e02ba559c0af0a46149c28085070a2a166c54eca9d00e12ac62ef859a955f06940f24aad86360d4a555c0af0a4614042b082789553021c13b8aa78a3a2a962f885629547020c1db80cc8a63177c2984aa18a622a7e2ef85268ad314242b44a9d800e0d3229fc5d30a7d2a46548854c953717bc2a6453b8be214ea2cbc5ef0b2d2a6609d8a97815e14ec54ac5f10a49052603f8148952703ec09445338a66174c2a94a918bde1452547c5090aa92a362aa80af0a1214aa53ac1a503c5295605a80b7061d15e652884ee829b01fc0a6430989ba2952183c309018e0c1a288c5110af106d653a857a836706cc0da84da8a27144c53c4a8b89ba2a1c289c5130be92a2617784d108012a1e26e84fc94e729cc2bd4a85854a2a0e2f1856d8be615b2286c5e50a1a162c18945138a2617842794a818a0216b41ea4a7f852a0aba53ec4dd09e529ee0d6802e8b0f144c2c34a7989ca13f22b9c5f70ae529de2fa8a758bee15aa29cc2890549143e287853894e717dc2f0456f8bce15ba538c269045916fe21285e50bce16fa537c4e505f20afa536c3f3020d29861938a6094d709e4534c54d14cf17bc2b04a6580d213a41ac459d8b3a174c29941ad835a06bc26d407380c601ca2dcc5ef0b71298e2f785ac94c3020c1df838294bf075c2254a5781060c8c52b4a5d80d20c841ac4a5b80c60ee41ac4a5980c603b40394a5787260edc1c141db83b6073401741b1836208b22e2c5f30b8929562788a5389f629462f08a4f8bee17d2526c4e109e5292e14782f505d929260d8826703e1) (q (ReplayFast.packedGroup 6 0x24e41af8365137a269c4db83df07260e144dd83ab063612ec2d389c0928f15b4153493186360eac06280c1089a10841fd893106a524e6034847580ca04bc4c8447188ea1354238490381ea1304481492784162682481c065170923fe10889ac8b4f096c22a85a691f704bc4e548f38b7e13d2471c35f144d2386006835291bf05540a8896c8ce3008c00b848589160d0a07ac67106d203d40348065090a236e1f18695825e2742242c0f50ce20194098812f0d2911ce24284e908e5235e26e84f891970df424a467180d203d4031806511aa19c449d836712560f8c465467180c603d4034806511aa0f341e783d1079619c4465c12b117d19c61f1867100c601a403288d500ce23e449c80c501820e6425a8421127a0fec203825b1732238a327c06700d2018c47c806511aa04640ac88e3096a01dc07c82e9127a0ad412d8aa08987025c1cf430d83422dfa07ac0f500c60d841b1835b12662e3c1f1812b118d03d61e883cf079a0d8c25a84c311b603d4327830d1195193e1fd806700ca018c02c88ff119a240c479840704a223ec03d831b06e216a40b4852c861b0fec0328063061a101c47088df1532235a186c0c3018201a40328063128e0fe422a84ed09d20c34493864e91c30f8c4704a9986360ebc498caf706e1239e17b8a8691c3018c09588c91182096c22a831b0b4d232e1ad8363079e0f2c0318931080e0e64338c1990ce103d61e883cd06c60d6c25a88db07f6019c032806301ea23dc469893511c2096c5cc40f587f60194031805907c6239c58d825b173622c446580f502a201dc0b38a989737018c5cc812b11652e6602c807701f205bc292853b031a04ea58dc06500c6237c09588c891cf019c0328063119a04ac45b48db818a0304033806500c6016421088ff11b6251c12d8455172a239c03b816f163614b25cbc31b06e12e56060802102992e4e2b682a296b32d6427a48a9915222940a988b2915305540a888a89723288c48b4b3180d2018c4638361117d0016009800516612e3e034806500c623741b088d493b304bc4ec4b8b80ca018c5c5411f8242047c54a4a2386c60da45114b8d8a2a165c1a54b8b971622ec0328063025623425c5c12f0262263a5c4c1e90a66048a493c06500c6236c15c8926970f0c4c2c685fc931b01a40338065025e04c44c6899108a6265a5c2c12f0262264a33cc1990cf11a0634081990cdd2e0e09789d688e701a4033842908e52e061268b3696ff09342ed45018a0207925bec25b03c92ab61e98aad0b612dee1e3835896f30e545bbc32307052dd612880d51569169e1b984a90b7a169a5b9c3fd02792dc60b780f902452dbe02e81770a552db612981e896d7056431d437786ee107a5b4c50703c92d9e26f84ee96cb13b426d4b6386fa0e721ffc41307fd2d8604b824296bf014404f4b158106020458a4b5d91ea27bc1af89f095232a440384a07940e26041198a0e8d1f12843474b0d810602045864b5b83ae11224ccc99902a6255a5acc5e30ada161a30fc61f010602045ac4ad595aa0a925acc49d161a18922b8c10d0ae20a925abc5e30ada2b62347c0830102127c3474b55810601fc2074b5380fa01fc0af467f80fa0204121465180fa020412246458cfe194417b86448cff0bd417d867e96670eac599468f961a1a3a5a3c4e1058213cc28885ec9353009405d812892df05540a8896e8cb7104c32d41b7836e06e426d499587560c6c1a9898995ee0dd21d7c3af063611541a9478588aa0d4235dc07b075a170a0bcc25902f22ad211dc25f04761ade0d5822c8093012403945f5893e1e12265c5f50bc10b161c4838712b50af615e84cb0589157e12682511351156e1fe837084ef16142af4225849609dc2ad82248d5b092c0d18231044d1a7e1d9844f0699189e1df86268d2b26541f389908d2305f413483048a270bec2894685812e058a33dc1cf055918ee07e814482af055c35b4627864e0d62307c097048d055e35d81570b57178c53e415782ae1ab42db849f0c4e16ac34a863b093a1a4403d80750d3e19ec342819308fe183c04b839b098226222d5c6bb00ee01ec201869e82af055c34f439185ee0bc20abcb470bc616ac0ab807b00ea0f94196833b0d0a1a441e7839096a30cec1f24b4f89da0fe25a6c4ed05bd2d2e14482f905812d262bf856f0b0d18ee24e863a8ccf10ac24a463b86fa1a422a1c37d0811055e084807700ea18ec30781570a8617945a3463b82121aec26e81190c7613cc2f1856d0b0e199a201c41308052d1e53e86ba968b09a41854b43822e0f92141c42f085a00ba13fc27f05052d0608c82b0967f15fc59ec5e514992cee215844885e70a2c1794b398afe17942794b3780be167c5588a8f156a002c0f24b3595721662599c31b06ca2cc61a68a81950201c22cec05d0b961674091458388621252181c24f062214ac2c18302883f107c2044b2f82f604040a24b2d889e12a2595c10502892ca606b803d071a022a584c4351611119622f846509b52c9e114854e959316841a54aaf80f209541758ac884532abc1144a9195220792592c3b906b12c8e14a82ac96430e9c2e14b1f80ca06040664b1d8856111a167c2cf06092c6e2c284a89633032c1ef4b1784c6061457f454b8346089c2a581c4962b10c424d4b13862e0d2a588c4b101992c2e0c080651615) (ReplayFast.packedGroup 6 0x19409588d4802303e400b802300220c74260806300d224ec03388f9097624f4228806900ce11c433c869c863b01a4033806500c60ec4260831d11ee234c499817708a60c7c48484bf08e224144e0869c863f114c12680df166e0d4c006801316fd0c7626083b100ce0194031831706ba23740bb8901097601a4033806308e2241402c825b08aa1a7430283531562065c55a4011802e008c18e80f900d2019c031805902da12d4008893d125623e449b83b504b6038421186030a121a641978a9e8023005c011831d01f21044034806507f213a425a816d08ee019c03183b1056e00441ad842311ee24d422a869c8023019c031805911fa251422a869d0d6a18140cb8010863b01a4031831d125624dc1b3893a863b01b4499835b12850ade032806311a6047e1ad88d880db0d8449c4023823e01b41b5802300d2019426089d8823f01b41b480231321022e11b808a80db01a400b802300ca1a52011c36506c60d7c00b8065025e274c26089d4802f019418f806d07c6005c0118365025e265a011c06307c603140598b3107be230a00bc023002e1214036c3e3056e03e418f83b10996019c032850f06ca14e42608993134a05dc18e8961072a26e418d8211135a01ec12680db00b22ad40368ab1023e0d4c00781e115410c76260838511fe03440188067134a016418e89268a73143c1c283b1137a0e4c4dd831b0a7226341a945398b32147e2d283728a1f018c1c283b100ce019402c88c3116222dc2878393072e05dc46088a50636147c46384530b9616642d2837107f60ff45ca88b28a3f018c03388b700b212dc26288c911720ebc5588b748a1f01d403d88a5072a230215bc31f06c6132c1b080f9070a0ec42878063118e0adc03288b102ee031402c80e107ae16b42dc86bb0b861064460807507f62de4452450f884603e218fc3e3063d140e0d081e289970f8c032898f00c604bc45d44c7834a176a23ac25315390d262658a66868f14142b1431d849a068411b85df01160d2428f855103c90aee2708195957a14e2099c93f071622ba07cc2bb098e065418e869d01f20d8c1af86a508fa01941f189a700ca240a07cc4c7032a0c7434e86a508fa0aec033806301f20f8c480893308aa0d6c2af894881f3131c352831d0d3a11f426f84ef0bd6143c0ca86030576019c03184750266140c1ad80f9098223f207cc35b06920d1c031845511e2010c2d384b701f225022d3c1a102d2018c4a284c51222037c08f40f980c612dc07c45038d4a1a7423e84df09de1784527850308aa13e43544475898e0c7434e81950576019c03188f508aa247c25b891906b617fa18ec2bb098e065424484750d4a01a4033806308e20f8c18e893306b6157e25d894288eb12244b641958576065446d8195098e01a403289d90d4a122434e84df09de178452786730d5213f417b865e832b0aec23a84c70d4a01a40328063122e2354495831d1276142434c832f0d1a19cc0b481950982062c49b839f096a182449e83a90c9d142603480630d4a0c74245893a863b11f418e447587c60aea239c5e30ada14e215dc2bb063f018c0348475117d0aee26380c501660aec1b1835f06ca0c7c4de89b7137e0f7c1c28393137624c44c6869c863f0aec260836300ca04bc4c942bb80c6231426382ba863b11fc34e84730d310aee0318067116e019445888bb0182016430186a50a12230c59883a506c20adc15d80e1002214ac4648a8f042222e410588b5034219cc0f18311056a1bc445e42bb80ca018c0b488b0856f018c03388b7049a084445c401188aa096c55a8ab106a6004418f831d15420aec15b84ef09a61782263c06301ea169c26388c3118a142606280b307be0e140318067116e01944588069117e01645a883e507260e5c0b488c1114a01ec1d580d30d56131425b88b91192157c28483ae8d57018c03388b700d222fc463893108a61aac35a44c78b4e03d4034806700c6131c49b88d1098212ec4d048d180c601a449b84c100ce01a403188f9127612ec228893c898f131c2d380f511a223c44e088e908aa23ca4e0c4a300d2019c23b844f134311c433c48f180c623c41f189050976250c49cc35d125d24164a4835d126923c6031890500c612dc10588f091d3019c0318901041623a2479c8d101ea169c2638939094603d4034806708e223ca49cc0630982241610588ee91a303d42d3806700ca018c48c88f511a224e40b4891d07c612dc2628915123e241418b83b308aa037c5c083529273018c2d3835d0bff0f8c48a44c78b4e17fc26348e588521122281c06700c60f8c47b44c78a06131c47246ab88fa11fc35548e580ce06f4031821a8bff169c260850380c603d44a0891907c624bc18b804306ba250c28180f981f2084448640f980ca018c46c816900ce23f40d080df01f2047a281c06300ea01dc45788e5031a05642ff411f849a01642958a8f023e078a07cc06700c623f4126806511b2030402c802101520d241d581e5127e153c28180f911ca101c0a645a781ea01942d3893907c626841af89a7898204bc4e949a1898226460348065170525b646d806512da0d7c48148db80d201941b5836511b524e62d3893912da0dac034806511b525b6034806513b124e62d3806506be0d94481c12f120523ce47986b492070f8c4ea45a781ea031405980671206))) (q (q (ReplayFast.packedGroup 6 0xd0a592c01b16490bbe14782ee844b110c57541a3834608c4112455992aa253c2ac8952964b00ac1a1470f8256255a2cac5950a411c3638a870f08261c3258dc01b00e52bf659b834d15f3003445ac0130bb51dde12588b48ee71dcc433818d0e111dce0cc818b0e4d10961da83a9084912b61da84ac8587017402f82c28ecf011410b433f86fa103a194c33f0e6a1ddc3b3847f0ee60ca4363877909ba191c3a54aeb80ae07723bac1990eb10cfe3bb833f15d61dd219fc477067e1dcc23f876695d711f43b34add886211ba56dc38108112abe2458b3a955b11dc59d4aa580ae26c21eac0e307a92a7602d8aea953303b4031818515f92a361d5831b069506e611681b90929297e0bb8122939b10ac24b468181b601c2008c0110d01246e4e6812f1235294e1448428948b0a2c1774a4386be2912520c28f05ea0afa513c4bd048d021e01c808681ab025c1ce408b81aa022a181c16b0605285e14081cf0441285608685868c8f0a2c214c10d15a90cfe2148b5a8187104c53c40c18916030452f81d7089213641f182b081830ca419f848b085e0cec216844b088e06f426c84d507ca04444ec802f00ca0304061830b05be191a4ecc07d01060e724c9c627164a0e6216fc2df03ea0b92463c4d7020d1a2e19d8446867f0cfc463432989160ca4343c1d3167510b62168339088d19be17b879086532d4c19444b18682231a194c48b0856111c2248339068206f40e58329096200bc1f189928cab07e4172463389b2135416f44b18c6619bc008868b09621952233c46709b5107e204840f083e05fc06646478c661a1c00888a70c8d2026404887293a7233421049d184620c4a4d6c4af092d193e1188b0689630bdc0da864f15b2088c09a856b092e102c52784a3082213fa194c9a509620ca40d589ac939706c448849b1810626c239ec2f905ee1cf24e0c2f705dd26fe4c78b64937b050420549bb8476125a466c0b5119926de506897b046e279a06bc03d01ad26ce0bd8101025126c6191802e935b032c11644b18856125c24d84b106530ca41c149a788260cca09fc13f02b921062728b4a9013210417a8808934b10ac333849b03562642486c90d142a0d7c50b49a1964a2dec264498d89d6263c26d47e18fc226323ebc2f70fad265e05b80b50615245e1b0836d122d264e0a0815c9323126c259822c821f043c0174299852e0a64017498f8536263a2fbc0510bed263e14e802e919f1374467498d902e0bec3f7496d82320aca4a4c4ed053a136a4a2c4110665250604b839a927f0bdc17647e185f20bdc3f0493d824e2d3a49cc5770bf524d607f84da836b2b6417b81b492630a2c14487da924f2d5c53345ff834a17fa48fc08f02bd2446274846e91a7274c469836313a1180e1c38602920b087c024821892070be4189490195ba0f5a47fc49d0ef123ce19b83e491e307240ea802e91d322dc3f748db8b1e146a20cc0af0b26106246cc13502b9177621385dc91a301a454648cf94a613ca466c0c907bd232602881608b7f16fc27948c78916076422548c58512138415f46ab94ce1aaa27dcb8709f508e611c88b6907720ec15348c3879e1092217c42f03961122447c4dd09be223a460c4e909b522fe02b805307c9143628684f0917b16fc53348bb8b76167a453c8a7149922e60e088b785120a8a027c04f013522be14488ae916b0ed455548b384e60902458c47916cd22be0de82a286530ca4191848b088d19c62148670914f0a2456d483b950613d23c2c18d0e091bc619e8b428d170044345468780221a1a337c0110cdd1ad60be830a8d572d9c3e946a98502091a352c4e505f213ea0dac1b5160d1a7617b8a6714e62c1a34cc5871506299a34ac3290646111a0a3c17b0202051a346c125169d19e6209834885e70bcc0da8ad88ce70bdc41d4671890e1122239c4731499199626e8b388cbf11f444c464f85ee2b12319c0110c6518ee0e984488c1b26c421189b28c13122c225460589ba13843c6460381ba2ab2289c4e50a2517fe0b88aae810f037c04345df80ea2dd20bcc05f02f116760bb859c8bab0ecc59645d381da011a1e0c3cb0781022e01d808a80db0d9403645cb82e62dca2d3c3b30f09035e06b8af88af303842ea456381be2a922afc3ab0ba50c761d1831c81eb05fc07a40238072008a29cc2f914f106c613381b08a3f1404332450f88aa0012280c07700f20bca13dc23104f5001600285008a130f2427cc1850841132e0d28b6c87830d8c197437182fe18ea199c4dd0af213e218ec319070e0dc215bc45d16f503e60218367087a0cca07ac3c1080e1082062c43306f61252059c1a903e101660258072802f11545be4011802204c400880f900ca018c02c88a702aa005c0848163063a2364031806500ce233403484c10976237423884530c19016603180f900ca019c46680c5002e02cc15b88d9074a0d845c780f504221a94467824d09960e1402c44cb8ce22e3a02cc60301c2016454f86a9090b05b40b583488167018c03280b311a613041ae88dc810f055404342b780ca0adc1af836313a50e5e28f85ae872b09442e140c5802204245c540b3818a02cc1cb83de810f08dc043432f865e0da41b58a46865f29041b68a42802f00440988016863b03d430440f98256004207ac42301e9008e0aa80d30111005e03180690022) (ReplayFast.packedGroup 6 0x744b0815b129603840bd894d00ee05945e0895100be06044ac82590306258c1a388a506c6298a1a3cbc112a2017c00e896102b6252c07083a502f6253403b81650302256412c8ab5156202d4039804b12b607161ad8b1282b700744b080e1074a2f044a8805f02ca04bc45281c512b205f44a6807702b60d1c55a8ab106a20d8413ec27d12c90d1e5e08951049a2554021c12f0085056e09788a51782056c4a8427d842a1c3a0e2c01d12c20e94070812f114a2f044a8825903d2056e2298ba0803b00744aa846f00872e3c452401d88de229406f8bc112a209345da896500be059405a85d5129e00740d0852900e61ae4225801f0d06010c2b285610aa2170c0f28bc9089a296c4ae404381be2f044a8824d0ac609f44ac818b02fa056c388401d88de22942948bb512ca1ae45e08951129e06845da846f114a037c1268965016a256c1a3804306ba254c4ae8073003a007c52d844d03ca153c2a885050aca07142b1822f14e225625dac46f15fb2dfc452446f88de259412284b712cd11be06c8bcd178225440b2846f12ba114c1b28afd0b9309645da446f978225445e58963179a0594237895f00f617244ac81790aa22f3c5e8c3ef12952f3e12c82b903c6003c5504bb98476254a237c3271782254423b80c90c4e29942268bb912b600dc1b580710a2a2a6c23a8953086212442374bcd978e259c5e5896307620eb44ae895f095e189a5e5c183082d2f260568bc112a2114c1d881e712c6060c0c2894b057225625e2c49112bd2f065e08165025e03644a58957030205ec0c1820103ea07e44ac894d12c625944a78955049e01dc01a83ef12ba0d941d88a9c97730e4c4664bb784a209f25c5cb8b12b12e6e5cd8964848b2f1c122896512ae2edc1008950976f2f1c097894b01b2059402d818112b209740bd894d00ee14ac2de818312c613dc2568455178509165db8951082e096c0b280d9178a09125dbc05b00d605945df8bb70b92252c4ac817b129a01dc06c85c312ae15845dc4bc787660ed45d9895c978b0d945e1c3ef12b92f0634f88a4977f1a7c5d84bbd92aa2eee0fc8956977307e4573cae712a92ede452825d176b25642e4c181082f04bc4a540dd84b60e841e283b9077e12ac4b1896112be0db406e85c9082e0f621d1c3a306320dca13bc95b062e09da5c4c1fb040625542d189648d3f07fc4ab4347834a094c4ad894f0d72010c118869f068e0712108c21112ad2dc61b58a6986b20c844ad41e982ea017415c8009156a2a842a8800f03d10026004800b1711038e071824904da09a44a889531522253c23a8a690d3d14ce124826104c625444ac81a5057207a42998b7097670f9c4b14bb1825e22925d7c12f175b04a44a54a63874e298a5d5c5d5129d12e622984b912c92ea603180eb01992e9e0b5824f0b85095603c825515692e964ab82d112952e8e1b08ba196fe25925cfc24d074a018407180b907920f0c4b1895f00f605b421185c30b5a2e7c1ad805912b52e7e1d283d300b20b125cec0351731173e1d885cf12c52e6e1098954973303740384b9592aa2e3e10789569177038c1ec469f846209e2240c2d112ad09de227895b0d720d7434f88bb0901095e12b822704ee12a25c5c2cd12ad131e03c84c695232a445b4c0e304b60d8c2874a99896e25922e7c3ab074a257c4b080831531067e228824d033e002c5b4419f849a017c2ed8aab033e06941178a7112a5091622885cf04892a4645285d58412255a2e7c00300162a422e4c07b0746166a2d1c251089e0e942e7825101c6168c13c844f06c2172424f84808b4709442b085a30ba92e1e1f58962970b059c4d9894c9707005c4ae4b7f842a255a4ccc455062e0ecc1a948ff811e058a438c49f11fd0a36140828c907f21c44cc46738ce621aa403c73d16fe127c5c047ed8fda20fc17a88069703201443682f510792dfe24f8b7d96fa1fac17d881296fb0be417b87dc8d131fb417c868887db0fb426d473d8e7a1cfc3a382fb0ec91cf639e874505ea1d52059c0b3044120263f0880896f329344024b758fd20bec4084add87ee136a47dc8fb122926e656e89b90716258256ec38d070e257a499c0df0be1091612d859a8033006412247df895e2b720dcc1b909311f5e17b82f90fb51ebe2108b5501991a8617c87d68d371ebc2c3881e8d130bdc3ef461186c60d6c499460b949a29cc5254027804e06343448081161a26b434d84790d41009e5868b53010226b430540198032009c5ba460b8d12184423c860a96eb0a040ee4b15810601f41cd446d89ae1364236499d825e2722096c12d135d0cbe23b8365065d237e46f899c8d132c3434446b9929e10f44ad46b18106020424d4689962a1ae4358847b0d112dce016802b053d2db60f7828109122d9e10d8045048d0a360e7824082170a3408582a4957b138455e88b68e371c6c25086ce96b70bd452583131167088c4594b4f811e091a1b8c40f06e21022578c01d15e12d2e1748218833b108c0ce45e78622093c2f348d78826235a591c2fb051e0bb24d6c431135925a61738b228b0712bc2c1487182aa25a240ac45315f91fb6438881505f61fb2287c3b30a1d03460688070968705ac070852c8af7292c17a857a92d705440aa896a933b26744ae499b82a6266a4cec153133925a60a88968966306dc1164b2d864a)) (q (ReplayFast.packedGroup 6 0x25741d9830312a21154052894b02de01dc02e844b0a5614b454785a1002d105e0b3895d076602944a5816f089601dc181895108aa17621fbc16712ba0ecc181895108aa02944a5816f00ee112c15a85d9061f059c4ae80a5129603cc0108025003a033c07080cd12c20eec1db89630b3a257a181c0a5177e252a107c0a5129601dc02e82eb0605068e1d083a50a0a03320b3c0a51296017422581a3061e1134107841712a211a44b38167129a01dc0b7845b0a5615a42de83f712b22eec4aa8bb705f212aa1fbc30f082e25440f683f70345116e187841712a207b40108025003a033c07080cd0772258220bc0a51296105c0bb8bb2882f02944a581a305722564225830f089a083c1e283f7856a0fce00e8304878b098c134895512a6037c26342458d3e2542107c229114a0c3c22680a51296006c3878073041e07fc10480ed178e25544a8894f12c209144b343bf814a252c0108025003a0efa187c02b061e0d621dfcb1701de256457a82b912a10dd62258a4912a601e454e430f814a252c00d80b900e62ec20d1c0a51296112c07981a307420f141df83b912c6257c4b0817700f6038455041a38036068c4b0822914b22292114c0a5082d068e5d980e100560d6422680a51296112c0798177074e2a8403b8009129a25440b3c1050699040e5dd8950820314f42a881a50572078a052c44b01e60404081894d00ee02940b3822912ce0994138826b04de25544ac895312a2037c175805f034625741f9896308d6257c2e583ad152d068e052822912ce09bc4a8830f04d6254c0d2844b04ca25540f2845312ca09c44ac89570202253417580df0416253c18881a2861f0294114896704de2544080894d04e22564135895305d606942258b2684530294187895504be09844a989510452153c1ba844d08e90dd6114854f014a0c3c4aa826112a2097c4a981a5170602940658b04845304044a680a5061e2554131895904be254c175826112a206942258228861f2f0c187895106ea229402d8101129a0294136895901be059c03b844b076614ac2b4831101be2eda1bac101129a0294187895104da2564133895305d6256418880df034607dc4a7430f81be0fac4b183b502ce017c080894d00ee112c2304017802e004c1a94171806e29a20b3c10102ce2532052c01d014a2564092830e81b7036445240a5814a05c420d8101129a036c4a8810308ca017c1fa84db091e11ba0b8c0a5083604044a68077089605c406d895100be040c232852d0b52116c29f80f312c612b44af83fd0b960bac4a9848f09b60dd418d83f712b912b64a6805f092211be2ff895288cb11944b183b1075a25744af846b891a2b72232c3f312ba11941d5895e88cb12341fa84da88b7029420d8101129a05c406d895100be01dc081844b005602bc22d896308ca0e941f9895c88cb00ac08180a5020225340b880770896036c4a8805f083602bc0128021003a116c4b1856712c22bfc573445b876225742328b7a88370084012801d019e038406683bd12c10296080894d02e2036c4a8844b01e60084012801d12ce116c06780e1019a25841dc83bb12ba258c22a84f7014a174425640a581c225841dd8963076e257c1fe80a50a7e164c09d81910835116e4b38101129a05c406d895100be01dc225845b08c32ad455883ef12ba115445a835288b7040c08083b50766258c536895c81b71204081802903e2036c4ae834d88c611ac26d40db820600a40f8846112ce1134080894d089611bc34f88a508b60ecc07080db12c225541db83bb03fa257c4b1896506360ff41b289890699116e34f845b114911be081802903e211844b38021004a0074066846f114a2e24076896088df0094010801d019a033c081802903e204044a6844b08b711844b383b3089a01dc27484db08b625941b28b851565112e124846f12ce00a422584cb095e07c2282c96101da2ec2265c44b177625541278b8a88df112c1288bbc88cf0d8c5d188a488c31184233444b92a209644ac8249003a0c2a167c249003a0b3a1cbc5b511750d1e0b68a6281bb114412d81e50aae16d42c280dc861b2ea45d842c58752097455a40f9849a037c1e3816900be091422683590c4e0f9c18a832112be258c4ad86bb058a08542c880f912c9091612680df02d206840f28a8f07ce258c1d38b6f098e0d1a0c1c453042a25920b2c265159d056e54784ca803b0e5c12288a5030600744b080e102b625745e0895102ca032405a83a7009201cc4a7801f00960d644ad844d06ce14141868b9a848b060c00e896102b62574064836906da256c4b28a5d08ba09144b34183803a25840c183a7072f258c0ad83e712b9060e22588a5003a25842cd8959030a258c21180e1030614145e0895102ca02d40248073129e012c0d0895b0bb6096c4b3846f072d166e00e896101c2060c0ad895d17a22f044a8801d12c20384282816504b22c02282c01d12c203845e0895100ee029c4a6817b02fa252c0f489588897112c03b894d02f6105a225c01d12c203840c18bc112a205942e4859a830711340c1844b114911be5e0895104a612444a94397803a25844af89b906320e5c1e9444b82b6257406480b506b2007c0394183889a056c4ae81650192112c1ac86270642257c4ad807b0305112e5e085c912a10d1e03d8bc512a5060e01b8a9c82b7) (ReplayFast.packedGroup 6 0x1a64ad839307bd019e1a2802700c625441268009114a037c00e8b69014a0d8c1d2896700ce254c040826b019a01944a581690c0201a2033c06312a20024452802716d2259c1a280a500ce2564138807102d2252c58f807f129a05cc5c3407180c6254403c83a5001222941b18027049a037c034c05b0a4d019e0318951034a01e41d28009114a0d8c013824d01be016c29383a5001222941b1802700c62544126806703c6155c54d85150d02001c564406782ea252c15a8b8480c700244528017003a028c5d74027804e2552014c3631731009e014810300c6009c00e845108a6259c4ae826511a1018e00488a500c6019c03480d912a225741b28957040a253c0d0803500e214542cb8a9b03ca02b41a8406380c6259c01384770012007406e80e312a211c40548af3019a254c06d826300f211d44ac855107ce2f1c0bc896281c703740138009114a007457a835712ba07cc4a780d901c5037606e810281c700244528365006a0e8403885150b2e0d4206ec06312ce0024452801d04b602a4579895301b611d454d851501ba25741d9800481bb00244528b71001222940b880708153096c00488a5074202a4002895d01ba06944a9823b0342253a002c365000902a600480da80c7009c00488a5003a00841328961019a03841e383c312ba257c576859f151e2ccc01a894f03e6254423a8bb880132e542ea8b7f12ca038c4b3802700c600244b080ed003a02a41dc80cd129e09145bf89650492037c22881a103ca2ba42a882310aca254c2b1826912b1038e5bf8965004e018c004896101da007405483b9019a037c139826b04e2256418885d50ab102a6004896101da2dfc4b2802700c600744ae80a901c6259c1de80cd04de09ac138895112a6256423a85510aca09ec5d540e392ba00244b08b7f12ca17542948276815303b45bf8965004e018c00e8453089e25444b3826f159d00261228b7f12ca00244a580e3178609341d2836108a622ec2d88ab10aa22c3a004c24d01be2dfc4b28169001225741d28361102900260b4824d00be2dfc4b280df001202a429585690ac625644ab819f0412259c07c894e81530e9c5d9400980f6257c03b894d00f2254c0548169049a037c313844d001207a415a869112b1038e2118b86814b25744a880e3129e02944b38b690b4605ba071c24d00c203841d08a9112ce0f0c1e4895f12c601ec18d846702da2ad4558834a814b09341e1895f0792258c233807b01c20e845cf88a5006a05b454e40a3825e2e92021c321056d00a61088964804303bc0b2401782ce257400b894d00420ec41d5896301ea257a010c0430052258c010830312a2059c4ae80a51296112c0b4812f020222940c1870e80870c0c4a8816712ba02944a5844b0086028c0d1896708aa07a44ac826304d225544a980e308ea25842ab85a1075e26644af8a5712b5028e065830312a200a44b1816712ba02944a580f30146038406f896112aa0efc132825f0246259c4a9853508aa056a0d1c30312a202944a5844b01e609c4135895912a605d415c8afa80870c0c4a8802912c6005c4a680a51296112c079840712be01ec02181a312ce09c44ac817515dd068e00b894d0052258c203895f07f60c0c4a8816712ba11544ca4043819600a44b180a5129603cc05180e101be25844aa83bf024614bc2d2804282df2bf44b24043802e25340b3895d07f6101c2af895e80430084012801d019e038406683bb12c100a602189510052037c5de4029802e25340d181fd056a00a4021895104da07c4348895300f21134052894b02ee059c4ae805d089614b42d0835102de1c3a0fec04312a2068c13680a5129605dc0b3895d002e2534082844b01e600a452f85370b4207f4550807900f600344a9895f06a611340f8849305ae136a0fec16712ba037c20d830f12aa07f44b341a3808625440b3895d0042009400e81a3041e033c07080df12c225540b2826112ce0c3c0fec44f03fa2592107c959041e059c4ae80f3014a252c0d18a5f0a6e1684298804312a205dc00b894d020a0174225802915420954006895306a6099c2268b4d03e1083e0d1816712ba03cc052894b14be14dc2d0804312a205dc22581f902de25541a580df001a2a820d1c04312a202944a5817702ce257422582b5177625544ab80df03fe07d40b788a5129e00d4038851906ea2a742d0844d11c105be10081ff12ca0d94452404382de25540528043129505be052894b02ee059c4ae8229114a0c7c13e413d88aa040659b8af906a5005e080801712ce02944a58025003a099420d830d002e259c052894b02de01dc0b3895d00ba112c1d083c3077a14b44af89610b420c6c233834a820302944a5830312a204f415c8959056a255408083f2827b2554080816712ba02944a5813d12b2068c2e78bb08347255406f80a5129605bc03b844b01e62a8209ec10101be0c0c4a880a5129617340b3895d014a252c0108025003a068a080c0df002e259c1818951014a252c0b7816712ba112c079801d04e209ac4ac895305720bac080820f027a0ec41fd8acd12c5005e1818951014a252c0b7816712ba112c22a83b3002e0c144aa80df082e0ae41e28958860b005c0b3895d0606254422a80a51296097c2998952802f059c4ae830312a21154052894b003a0fdc00b830f05720c144ac401782ce)))) (q (q (q (ReplayFast.packedGroup 6 0x76623584ed08ee10ac59d8b1d0a4e18ec217846104d5072e0ec81cb005d14a625087aa8a4f10ac4a445158f260bdc3d0450f8d8a1284385404f809e090a283c3dd07b603320b8ca7d0bda16342f1857d05ee05c43278ade8a0b1e0c250888c89971c6425086cc898f1d7c25088548973062c39444b390d211f442444ab88fe197a235c4ab08d611f443b819908d611f42558848895b1284443446b895611ac4348199113112ae235847908fe212c0cc8878890302d405c842088eb013412344678236119a238c10f02c511be26e84130b7d11ae23b84eb03de1f7a234c1850199119e089802e88cb04441f240fb81f60b8200ec37b0039118e08082ef90f60664426421988260a240618349043217e2080c10101f20adc2318a7d151611942f185e10afa0874177870d026e21140c9887488cb202c3798193103d118e38a818b109d0ade37487e303261fd2080c0f9056e118c0808465108e29f428985e1082608744224465851e29345a385e3025606642b6857d0d36270408c88d888c7213c0cc887c870f025c0af42b78fc606643fa421d85f6293c5618a7908220bbc09a840a81f308743f1821d01f2202a10ec2b705ea1a843fb413382660e241c3897c826728941c6897e8207040c0998387071a22b210cc56d08760a8a0f3c21d043203ac03940118022079a0e8c01103a1036e00880da81470044051446180222a92010c0110041116e008898c85070044141444b80221eba20fc011083d107600889b0883700444df429980220a6220bc011131d0fde00888f084ff004413f41db8022076a066c011019900be008802e87e70c4c111827316c10eb61d6882087ab1b140c98768879b027c5af804d07c90f1e0088adb005d0f1626d83c180222c22087c011022a043a081c10311550efe1af89fe877b0bd44e88a4a877304641f243b380aa2322108c2111286290c523426b892a126c1358b3084230f04108893a875f20a42508750875b127c3a443ab8e92128440d406380c6209a1d1c28f05161e221d0c15302a2000a0fdc1fb009607dc039804501720c841ac846308d2125c12381b086eb02ec185435787660d421a9c9cf0622271a19ac5990a920cd2096c12d12250d3e0e28b35165109be03b85f284cf09bc13386fc869b293452886a4868b282c4c5823314310cc61028af715190c7e1e18b76837710d40dd431b83321c92187c13704d10c3611182f082931e7c36a81370f1d051e0a58149028e00ac064835907f10c160bf8148860710c446042eb83321c7a16bc7eb093a1f92167c08b154e153215cc80d093a204a15bc6a110450a7e24e87aa848b104c122419183222a5209ec4130279089e12981a5044d09f617a828f04f704ac5a3427784561262138c1bd11c9041e0928106827b04dc09e426f84ce1b920e8c1c703a200ba133c26704de1c220d9c1b3069a07bc14f426f85f61b9a136c78f15a61e1a134c2f505dd099e17b82f50ddd09963e486df03261e8a131c12b108109860cc818b0ded097e4d7812b1391095636c81930f6d092652481f104de2732122c2f7151508c611887c8846b2df45c0423183321e8a114c2f71489089643581991135048e091840e84230d84308420f87520f52102c3ab172d07f61c383a283e70db45ce41c5874a07120d7c1af0449034601880d083d30c841f240b38166087a0f3c05314f507960d58a7083c72e4451641a3860e28820bec17d029106864ce8912833f122c3434183891618ea0bcc079159505d64e1812f11e905ce09b82ee807b00f41988595011105c65ab8a7c82df09c40c2830a82cf0df41b883e482cb0f3420a88bc82b711e426f8ac0827b2a1c2fc857d0b6e2a22091c145029605fc2044103925e0e244964101903e066440540f985ea0bec42740f3875a156a071c029074a2e3206ec04d0135036e14c84da815b2214250877a815700b4116826b018902a60e886a8814b22dc53b86a4814712cc5884099867a0f92038c1cf12d101a6015801f0239004e009897912e208c44bb406782fe0532032c667165a1252031c49d1065009e24f8780803b0e641ce80e90131005e0e986708027004c501823513c9004e11b823313c500260708b208007000c038400588461072001c01302062f0c0018597000a004c0778961001222941b183a50b4e0d4425c89668007004c0818515000a004c077896107de0fac4ae8963074a05b4001825912ae0b3c4ac40139786255400b8951049a007428a85971536009c031806503ca004c1a74063801203c40024027803a14544aa801712a2093400488a506c6258403283eb004e258a00ec955002e25445c3824d076205b4001c005019e0024452805b020201944b083630005005e00b801d090204a2001c527000600a2013c3b10b2e00140678009114a016c1a9800d02da170a003c03706d22e62002c071178600140558006800b005c00e8005056a2eb40b48006800b019c4b08009114a009c06f806312a2093403280051532259c28381e680cb1154034400780e2019405183ab0762257c00389628147019c4b0802700c6254412680df020204f4034c4531532259a003c06712c20eec00488a5003a2a8c003835f00d1001e0338961004e018c4a8824d0012229406f850f12ce2a64135845312a611d42ab8a9b0b4214541a780070d0101c64a580091761) (ReplayFast.packedGroup 6 0xb8416e8433024a0dd41fb411b84b607240018121052a2d942198a7f0236119a135c0a3092d096e4b48002842b21c428240ab878202ac01741cf884e115a090c2e70005031e24e874a8007031c00181cf05020a3412382230242202410a8199018908560628235042a1dcc3078298842b29f42f1857d04d6025c0c682668243000c1468223045e085414b88a1106e200435188650d4e1394525828f0af615fc2c085770bfa29041608a790d4a096c09083b515750a5e10a8003051a088c14b82a91072182c40142a980060a341118215052e08bc54588cf14fa0ed42f185ed0afa163418980df04a209e42b082a90c160bc4325826e85531f6c32e866106990a5e43388110fd2137459c8b22842b0854001828d0446066443587ef10e6205c2728b230b0217f406184fd10be10442a1849d10ad0856001828d044608540cc829710da0a6624e8858852f29f42f1857d04d70b5c59182b8842b088c0cc8215050a20643f88b3f05d908565458a7d0822104c2f185430afa203c59187e6818b0a643eb8b748007000c04ac0c5055a066404a40ff8c462aaa062c4c7033212b204ac49d093e1dc2001c095018a202400e8b5308c60154001822508f617d2062c807018a025400e8b5308c6015423f8002818b025400e8b5308c6015400184ab033212ca001c0c50006118c1838119077223cc2cd81c9041209ac2fb8470818b000c10582a91681025604a853d093e1274156818b0d8d026607f831b052d025604a82af093e043a04ac4630a7a11fc00e805500060c1c2988215012a26d404c8209026224a204ac3e3012a031210ac3070006082c10a84c10566026604c82b085670f8c2c842af913621ac0c9872a855b127424f8758852f03fc383428590320a3c3f842338822150a116c929025e273a0ebc92914720da451f410f8d9e062c3b140c5818a14d202ac62700aa00b4119409989b21ac404c40c783ae2aba062c0c512420d9451a40c586d60d74491409d813a0bec17c880c813b1f6417b87e4812b142c2e9839e80570dac1b68a368007000c0158b53021d00ae04e8095000610cc01584950cf60cbc193846c813b025400180c70057007c015802d018a08cc2c983810139031e2448284813b08b405b80c7013a05340af4285839e153a04ac003052e0a1425d839b073201f404a810f005a00ac19282ad039e157c25f860e855710cc055c0ab0b390a6641c886705ea200a14bc00316a6043c14b81cf12d90a5e00f802b005a000c1dc8325052d0a160018083021e0c8c1dc426b925228fc1b18a3c846710cc156414b8dfa20b4042875482371a3c30f40ff831a062c43240bf94122844119898681770c1c29940b38d62028c2c94003800602c41ba811b16aa26a405f80bb0842068448d86450cc6196c33640038006073c05981cf0a9e122450b40b38236011404fc0eb048d01561ac8b7b0c4e032c0dc401d891226b421884af1395000e07f81d503ae072414c801d0006046c103820d01da295426484af005610cc156829708c60c9c02a8a21143a0d8450f4055829208d423d8536803b0cdc00e400381fe07240ea8299086600ac091846302960ab402a837f06f60c9c04f80b3055e000c26b88cd0b4d02ce0e4846300560754155830304d602dc142822d01e202cc25b8592855b264424a4297883a2644032426b88660fb41f1832b03c60dfc1bd83de824700ac1c0812280070c1c00182670b2103fe15682b3052e119c2d084d909ae09ac1bf837b055a136426b826b14c20acc07f84630b4e02d42d145a7825210841fc45a3855a0a5c26c84d704d6015408d83df03c516861c083708b3b0dec24d412d825a27222cdc3e305520ac22c8c59b0b220d7c1b48a3a8b3728dc49083631469165e2cb88dc8007237c454835f12d6266c001459986d20d8c509459793b60da44ea459192460d6c492405580aa020c19182988ad3165c47a411f91a615a408f88d485330a642c8444f889e11442298a30889f27c422789fa8b2f27c41b189f48b27125c24c808307810efe1df85928b2b23b4477835b11d5164e47e88f706b623e21dfc3bf06d20d8c4fe43bf877e2802019c0330062000a108c90906b6242a036c06d042115a61b4835f13ad046e024807302360aca297c52f0b25078e0f1856911c624622c9c91d14660d8c517459188ce0aba2b4ca2306b62452141c283083508a6114856782a2161a00cc08100fa0064121427f8ca209fc5a780cc8abf130c20e89408ab70c5c07145158a2a1f3a2acc5d306be24722a7c2810a9d155e52482168a9f09041238a490ecd153619d86088a7b14f40c5878510c500161d38004833b03840ce40e386c6038a2a4c4e114a5121e06f8ba6801305b4004400582da00120cec16d033909c62438271114d14f638281990e4514de5148a2f06b628ca29aca3d12520d7c51c42a985520262299c80714410dd605e837480ab075402a82b2813323cc14b846701320a62171c24d05c509b623c87d08127024c05441498d121fb208ac14904d9043e08a81d50392043a08ac2ad0566045414c410f821e0a641574531893e1cf2197c28d039e0a045248b66809f013c120406d865e01b44958367126d14be48b891906ca28b2256c4ad0ef914ae453873288d711fc080434d949a17b42c6834d076a240c110c16d1575086e11082cd0435)) (q (ReplayFast.packedGroup 6 0xd842298882810b02140a58ac502a6089a05fc987017e28fc1c78778818b03e40a480c50e7a099c404847d06660d140c983cf10b1050e05b81ad0992123434a84470892041602b8083083503c605b81ad099212342248447020a135c5b280f081eb19bc3cd40f1816e06b4264848d088e0304078818316bd03c605b81ad0182132434a84af091a1124223849101ea0f8c5978083048603c4104800304be03e439e814904ce0314503860d08fa04343f087d481e31124078814304d507b604e87bc83d71d4c250882a8397064c38d41b389aa136432a8632835b10ac22484bd03590216042873a835b10ac4dd41438286072a082c4db035a041423040b7967610ac31d80b709761adc24b419b8aa2140a0b2c09702c90656378819482cb10c435884af0b0612244888463003a0a0426483b703360dec307839302c9066e0f688cd07be09fc48f88ff03ea13a407e81b30335075e0d5800303b900ae0eb802b124a0d9c49041d1938a04bc48341c986a60c44097890e816f02dc58c40fb80d2047420b80fa838f27c41d889f68377076418441b9968a2b8412141a5834a094c0bc41b7874225bc4cf4107853a041a071c48b085e2abc29389a508c22c72019c03301c5064608b83b307c9040614d81eb035a06dc0dd409789d607bc04b40bb86f206e204bc4890fbd0156160833706f608fc1ce4039814600e404b822f029e000c1408093060e01541ee810108fe13041748073123a283c4c08a21049e147202ac0390146025c140860f038e06f45b080930006130c4a0855f065a0dbc1be8491099211dc24484f50bc604442e285b702c2110409a84cd099e109c2028b930f8500e62358039003a000c21b810105d20f6c1558359060e0f7405185310176287425b84c50de201cc489835f14360e4c24c81910aad00e6235800300720ba405d40398912000c17480a3029e015418381010a62287c50e835b06c6286c48983e3008a084c1068203135e25ec4db8a0d13da00e4171419b87c6072205dc437017506460ee81ab15a105ce1bd802e82cb11940e8415b937a0aa2085c2330691028e00180a281ff04dc20140a388d603fc051810b02ca056c0b9819304ce1bbc37e84e1157a066c28685f10c1505ce3f88709050a15c20adc803018a1c9c41c815b1125059611781650332299c2f08a4f031a099c38080c30dcd059653385ed0b1a178c2b680c512620d2418482a3076a059418980df04a205b42f882790d3a1584330865d0b85059640887e90e06216c0adc1370bad042e30284f10bc2293c2f1857d021605940ad87c70f321b8c187878c82b7064c0ad41658f7e03143c486dd02e61e4a0adc2670da6030c36d40a381fe056c048c37d16aa0ddc207854302fe05941cd80910896028c13b4165897609dc2834115846614e2085c1150f5103fe12d826302b6096c24f82e709e217b42c682650bc215cc52785e30ada0bec15882bb157a0a24085803f087206fc26982c302ca210429c89030d4a064c0bb83b504a2037c07f41658eb61d5c30c875d11ae0f840b2821904ba12140c842fb8e821afc0c9873e84cb099435e42e78a86104439e834885631b0c36586c90d7a0be410c42658e62064c39b425b89ba138412d4263893e0ac212dc49f0e8909564658543094625120adc00300e206f424e825502b611fc45387f282b701c40de8abd00e206f43f2815b0ff626b411187d90d3a0b9a0adc15b05161f62029c05315ca047209ec5e30ada15f411440718006098c1328aaf027a0bec18d81d900e2096c41e407183b204f45578a670bc615b42be822900e10c6e0ec813d155e0c6c26542fb831604f455786ed149a17b42c685e30afa1bb417d84ca84cb04f4557826486371be439682f709ba1a74459850c85f72d6c37c426380062abc09e87a30e0a04342a487eb03b22d64409413d8006098c24e825510e204f413e42f594e622c209ec49d105a04f43238b6d111d09f637f81990e2d095624e825484c71274131813d03b2062c3ce880d021a1a62131c49f027a076453385ed0b1a178c2b686ff0dea1b6456f869d15b2037c2f7425b821a2d620cac43108b504f624e813d032a21640cc888a832b11fc23b80030fe606543d58289093e0ca414082b903be29bc2ba856d087622da0cac47f108504f624e813d10b2000c12a82f509c2065413184e109e2178c2be819302a2096a131c27d0de904f6001849d04aa0bd427084f10bc215cc0ca82630dfe214c406809d043a04f442842f58ff21f940c986ea84ab09543ce42e78f7a1ff442c871d105a138414482f50bae054454241e183c2157216ec00305af127c24e8734858310cc2ce41b3800606ca15cc00316950ace0018abe81c303841a342a985520f1a158c7450da2294c39d42af8e7212843dc40858dc602143de42a980fe020c2064299961a18242938282852f10ac24d831f13990a0e1a0833905050a3609282e4813702e404d426984a6152a12dc7f910a609a441342278e3a1284368421194ea2adc11341f78c4e2dec24c41d5921a166410841c9945e28a42ac853682431ad40af411b83ee0b6a089c673114501c6409883303261be201ac43306860f92001c11300e2000a014c0350051044e08d825b03aa0724001829502422d941468433036229fc08984670b2601f404184bb07350a3614a84ed16ca) (ReplayFast.packedGroup 6 0x27d400280b5033a0c444f682d303a1000600389f700b627d421183a70096033c03a800d07a616bc2d685b315721514011819d0112000401d80310012278447a820713d609d4046402981ca05d2011c005016a053c0a98b2b13b9001e014800707ce27c2003c02313de039400389728053008c4f7805b13ea23d41f389f1006e156a011c3eb138604ac0fc400d80b60e3c4fa400780b627d41c680eb13d6012c00389fb041e16bc2648ab901dd001e030805b13ea0e941c6800d13da001c284400d81d627ac03a804b00b627d4067824f02d6148a003c05b13ea0e3418b804b07f6001c4ee8407066227ca003c05b13ea0e3402580cf02a600f2002c00500960fa41f582e108c5001602d89f513ee108c4fb800713e200344b9807500c2016c4fa804b01c2001402d89f5074e012c01188f501d627ac12589e901da16c45588491151a27ca011c05b13ea0e9c02580cf004616c41c783d28047016c4fa8ab10262268c0e283e313dd00164fd80610096016c4fa80230af216c42d680290b72129c002402980962ac41ab402380ea016c4fa804b01c1003600389f113ee00344f980e511ea016c4fa89f7009600a401189ee80530e9c01b8602804727cc03d80e713d6018402d89f50096008c4f4824b01c1008e02880e701ca016c4fa8023005208fc55481d6805323d401489e0804714642da8022801b016c4fa83a70096033c00683d88047012c02d89f5074e021a006c06100b627d41d3804b0b6216b45588043001200341a5400793ee017400389f3004625cc021c0e70085008e4fb805d000e27cc01188f501d6010e4f58251049627ec24889e88047016c4fa83a7009603b42d8851701a1001e02d89f5074e04cc2d885af0a2e169455c800713d603ac0f5400780b627d41278251049627b44fd89e9000e25cc1c4808b13c206ac05c89ef00ae010c01140b9863a035c1fd83fd029e05f44ee4043817202c4190802f06b2299422f8934800f27a402d89f501ca23d400389f903e6278411f81e4800f27ec02d89f50086001c4f741338096016c4fa80cf07a60e244b980e7117627aa02ec05d12e603940f540ed8096016c4fa8087819e0f6202ec05b13ea27dc1d3804b019e01d41f789c300ba05dc2e184190b5a0fec1e983850712050a025c05b13ea02e405880ed010e27e41b6836711ea27bc07580e500960c841f389eb12e60d641f789f7084605b44e1805d02d209444fd845f08b604ca0b4c05b13ea0e9c03a80cf153e10641c2838907f6050e53089f28267093c52a89ec810f03b402d89f50172021c021845d13de076c31380eb01ca27cc09989eb12e603bc28d858f03f9021e07689fb028627dc0b489ef07de270c02e817702ea016c4fa83a9019e03ac07289eb12e6094403a8555010d05a60a189f700b627d41d480cf06d223d407580e513d625cc1c680ef084624020a1c3e701db016c4fa80cf0ad227c407580e500c20e941ad836113d625cc4f789f900ea021c28d8ab901da27ec1288525001205a2076c0eb13d6018402d89f5074a03944b98075010e146c24389ed0b1e2b1c025814303ea27dc07689f3040a0fec28440ed81d627ac24889e903de03b20fac0eb13d603944b9804b00b627d4043851b158e050c29085b5074a033c21183d683df2b1c356414380b627d41c2838913e60c8c248834313d2111435689e0810f012c077838913e60c8c04381f881df022c076c20d13c1021e0fa8087088a278202dc05b13f603b407784b7043d016e076805b13ee03a61f5817480b707fc07789eb094603b447a805b01d225cc1da816d0bbe2ac40a181ef16b9050e0ba83ef028627c20b4c16913ee0fac4e141ff81da23d409881f987c6268a0fac34307c60e14011c023134507be07681eb87de05d20edc8f513ea15a41b48a5d13dd074647a817502622a4c4d141cf837a2aba09aca6705ee178c2f6857d0b1a0e1c1898273026a0c345b0414182820cfa0e6c1bd1559072e2458b1c83931a1408485870ad615b4561858907e62c1a0dac86f0332227a0d6c41504ad06a640480390469060e448882b0f7606d442b40f386320e2c07988db0111052e1dd84688293000c0a487d303ea052c3d481f903fe080417482cd05a2060a0a5caad04d90526001814903b20ba20a4c4dd000607e40ff81f50402077c27885e90b8e052416682d102962cec0c186310f4618bc0e784a3094e129426483cb0f42127c45e816d032e13dc55581d08297000c0a587a4830707241a9812f1251052e001879705ee08b20a4cb3b09ba13c42f0857303be05243d1878b14821e520a4ca490072090416b414396260d44515845513dd0416327850c81f3139415f893914f103c617b84790d3a127c18483490a1a037c0b68776803b005c00e40db8f662b6441140c58ada16dc1518ad909a2207c40e83ff104502de2788a67016d02fe370872f0df606d438340b789be220a042c0b70d2a02141c18b1d16760f0c14b823b0991021605b81ad09921234224808503521a542578249020a111a042c0b7035a13242468449088e015c34a808301e2102c04281cd01b6076c23383f5118d021605b81ad099212340608695092212bc0fb80f1028611242518183081610440de83cd018a021427f85f9119e15b405f88e90f4d02fe2b681eb15b2072c3e64085817e02144ba89851306))) (q (q (ReplayFast.packedGroup 6 0x15e1df8591023e07542b1812f04b215940cd859480ab0a943d980f5151501461118109006a091c04780cd07be049c0f1801700aa10fc47d4035847a057a015c491097a0902006c01b07c6003200cc1d900310036001801109b20a6c14e801b0066013c24a849b010200bc08e84bb06560f9c20483ef06aa08ac11184a30212030425e84b5001a06f411f812100aa00ac104811a805700ac01a811303b2165c41d80570f7100d602881d909ea165c2f18947000a015c3de89a70069015e097810280ab005c02881d910760a7a028c49d0305003614e811d005209fc513800d0436061a027c04d093602040178069066e0352026c08302e500ce00d804d0151006e00d803300a20f92019c0a90037004414e829b09b2006c328802f07ca1074190849b045600cc47f841f02ba010614e8067127a0532019c01105360a7400d8651005e23cc0274029808a027c039401b8022136435883e50022136414d829d083a126c11f8223008200bc00d8057024612541e4800305060c8402a8315037a0a1c4e9848100e600a445481b70066237a02bc3e500ae0582020c011053a0a6c26c804107ca058c02bc41d047e126a020c01105360a74017805500360a1c001804105aa0b2c00083e5050606f415a822f042200a441f823f135605444ef4029817e076427a80290bc612742b682a30dbd0106008829b053a00bc27681e907f100d63da89271049006e008829d053601fc017801b02fe07a449e401b80220a6c14e84d9028a05340ad8407093608fc0b1401989ea0ccc2f1856d01b5004600d801116ca10cc21584350606000c27683e500ae00d404886850082041c00c802e803700445b2843308560c0c276865100360f1408383e50686024434280408037004400d83e4809f01c404c401b80a21aa2008c4ed0006006c140867f078a045c008401b96ca01740278b6508660c0c346801b03ed0176001830316ca044409284ed169a06cc172820100b9006e5b28433003608ac181868d06b2032409284ed061606cc16f8246803704441f1801b16ca10cc18180630d1a0d644c9809a80c704445b2849306e2120411e811107c62d94249822b01020c0c00180dd0732052c260805c809f0614219843506162d140dc899715c202f4065804d16d613e4017833f0222013a02ec4ed0022049403484d905be090424789a100ba1a32008c67f00d2004423a811c80bb136426483cb09da042420883eb05ca2d3402e81d90131017604c87730292137434c85bf0059016e2b38a4480b3000c174404b83b213d2021c4e10ade179445b81cd09e100d6215803480830c140a3403d8076005c24580c11676025c0de81d3134a0dbc01e81d9016e178c2b680c515b20df41d5403d90f61c4c0c9884c8077005c06082b6802f208400b8849110221fc26e846303b213c42f6858d0bc615f449381bd05ee1a7456f8105044609cc120876a802f000c3d84005802e1f340ec80050f9600ec3e68431095e232c3df89ad044600dc01687a10f9e145409a8a670dba178c09b857d05e1005e01d80050f9600dc00b87c900721f3201dc7b7006e00143e580170075001601e800503b21f32002c7cf0f4200b402087890d4a17ec2bb85f90afa292c2738037045e001452080df03c1010601683a30f421e243e782f909ce00f401b86350c6e1294253845101f208bc520857702da162c55d8ade807b11343d08037045e18d43e784e30f9a1aac2f185e10bda15f452785730b1a00f43c486a50a7212940168adf149629040b680df034900f622687cd0d5617b42c685e1149e1f3c3d08037045e18d431b851503762a1c18984a5094e088201dc49d0f9100de39b803b006e072a01dc49f0f9100de39b833b09421eda018c3e516c6059c0ac833e805b20dc016881f00061e4c01887db09c200dc41a847d09de178c2b688af155d00de00182710f2500c60168aaf03a6038a016c81f1066000c3c9883708fe204424f874f00c60a0401681bd0c1e0982016c49f0e9e20ec084810d0d0a1bda014c71d0db21bd434e86fe80470bdc08540218282095437883c0801b013407e815902390026016801f03b9001e17b81ba800b0be427d40018002001447a8007138604ac02389a2800f001447a800913f2001c4fa800100b227bc1f7820d042627c402289e113d625cc11b834e800f00244fc800700fe001447a8001041a174c022821313c2268c4b989eb00ea034c0aa85e7160627b428d83ef07d62c2c4f889f7038e27ec030816d0729002600389b302f601fc00288f5000211dc0ec83ef00b20fac00489f113de071c4fa835d1626167c02489050b762784010843d089e120a004c00107de01641f589f113de27dc1ae81c5156216c42bc4007800a23d4000800716360fac4fb89a3000201644f7804113ba0544024804513c225cc06980f313e600244fc821313d6179c58189ed0a36060409483ef05b227c40e3848d00c209bc12889fa801327841f589ef087a01041f789f1038e0c5c1ae83351625001e00288f50002011a002c06b02ea0fbc03580e9038e27c409889a301b20f8c4f78b5d006e2a045894001816202d400284d7000225cc07288f5000e053c09881d113460a5402680fa800f00044b980e713d6001c4fb805b13ea108c1d3804b00120e5c2a34009800225cc01480e713d6039400389f700b6) (ReplayFast.packedGroup 6 0x2b540178007002221b2017c7eb10260874436402b917e0aca007c003005600bc3e884e1001e229c23985e30bc217b401f857d0ae61634031883c805f00ac00182f904620a2413d84728057000c01588050e861e2c0b887dc8057000c00c802f0dda1e2c40287dd027a29f2008c4130a26104c06188d708de230c18082ff084a0f4402880490b5214fc09c840308020f841b9400f94fa2de2003c02b002200c400780c10082299c00380351129001e008800f000e00c406087ff105e0a3c42e82f9135a088c33282ec801f001c0148010800f004402585ed0b1a178452785e90b8e178c2be81d9056a1374018814f001a010c3ad86210e9a2b7c00388e702da094406f83b50076011c0bc853b001e069c09d89c08087004402580310182127c020c5e30ada2174001882f0f8200f656c828b007100ee17b893f05e2133c14982910276150429f85bd00860124254806108b1004601d88850022067c056803b806200ec0608896807720c4015885f05ee00c424f877b0392000c3e240398bda16342f1857d15be24cc49f4031807200c4175403980621c02017c02f056a028c00187a3051215c4382402f800600bc2f18a4c805f00bc15a80a30fa21cb42b6857d046a016c41e402f89c20be401c802f09e20c241a485e10bda0ed40b685730b1a0c4c12880df008100be15a803908ee0134139802f0076077c02784a3007a0292027c2b5014612e42188910805f0ad405180030dbe064c017404d809a240a020c0410951013659e858a808316142de804d009e017c15e4039856a00d401c403d837a0ae201dc2f9118a144456b403981460be427084f10692178c2f0856d149e00e40c984130e42045402e80030dbd00e627084f10bda163417c8309094a129c3918313031e062434b84e109e2178c2b6802f047200e201ac47d002d00ce12682ce802f118c01a8041002e0034019400b89ba012c2f08a4f0bc615b40ec8ad911ce1a74003800b037e06b200bc03500820bbc0ec8165001a000c00b82ef0c3a1ccc3b7876d075a1d5c26e800a806b0bbc21b800300760ad401a80c1007a08bc02585e30b6e1b5c25087ab155e00143d989a50f220dbc1be80ff0f5900d6177803b0096178c2b681d90006067c55781bd006900ee0338003086e00ec0e782ef033e14aa033c2ef00060304117843700761384215848b0d1614a414484290a1d019600182ae80c7182c1de82691481017603888af0dd9015e18380851349009e013889c8017002c078405580160b12028c00b1685013e0058b6e809b002c2964049801602ba023c00b0a49005600580148087002c2a9403980162aaa01ac73301b6249c3a4403387aa1d5a018c18d0316216a015c8610332224a005c02b0062178c02580390cd600cc03c8035008e292c2bf856f005615ec01885e309c215d452080a10016029c02188b1117229aa021c079005600d40238a4b0afe010c35940478062178c01584f5000618ac03c807705e606f455680510c9a12743244039805616ac018c04f0afa0a8428080310c2a127c024804c80630154150857d006206f401c854d009900e602a802b001a00e2018c3850afa140401582a10b6e15b42e2807700f60a9c15188b70212133c2688641008e07640268441065a00c4202865880ab15f428082a10cae128430a849d033e0132028c02b00721932027c0030afa00d403b80790c5a0e4431f404d8a3e18e2024caaf0c2a16dc2b6807700f606f415184a109a2195c20289a506fa1962023cb510cad00d60158047039e19dc0148003039e19dc015809702ae0bd401a40478092178c00186310056229c02340498afa000c01a404789ea07643214041893e005a01ac6310a02194a019c0030c7d00be0018004805719f4015818b0c2500ae33480030c7a00bc314802b02121a14349849d01821aba017c07700f2000c31e866905e606f40e08aaf0d5d00ae5a485008053127424f803900521dd43b84029886e006a00fc0cb0175006e00c800d0035006600f800d060e0f8c00c819100520464084800d00b20304231802b101208d40d4847f093a07b404e8b59105900ae50d891306d20dac50f84c1144100a603980e502bd0066140801f0222056408b800d0032091c02c802908c201fc0178327009a0e04231814d016a233402381e28053007c08c8159022e044403f8019005e090c0068059078208ac2c1849516e6136c0f884b5120a02d40a683e90551007e006805907ca0304342802b003e0c8c1908065097612d4231852f00520124072816280570f94049834280370264051853c80332b8c1234011893a225a006c02b0066004414d829d001a000c00d8083005e0c9c08e8381008213640af823f011e125c01a8019082224f4059403589da0b640b783f88033004426c802b001a00cc14d829d010600bc19383810082000c00d811d02be08fc0478019024e02ca00cc01109b200ac006803305360a74041802f064e0e040208003003604740af823f092e128c027841d06fe023c1ef8045037a042414380350592078c00c82ee806b011416d820b00da0bbc0ec8054805700cc008829d0006006c14d800d083a020c0178327023a0e04020837f09b2013c14384ed053200a401584970456014416582c9058e0fe420880350212091c04783df056a132423b805705de015627a8a8300a9)) (q (ReplayFast.packedGroup 5 0x600580590016000400981a2800300040068003041a122400a802b0012002c0098307122600641f183f1025900664c98a1b005e2872000c00b00b2003400f800500260c1c51089e70042006424480591442007401180450426080c4bd80011419008e4898027005200b40648a1b14ba287200ec0230039007e01080190016003c00a86f1003d009e48981a102622a4c4d7401f87ba01cc02c8013060e28844f38913098a009c5068217036217c4502400f801601640074015801a0052007c3070026287a005c00b001b0304010400b800a127c006800f0332002a00ec49f001d00460088341067a005600d809480230054008801f000a0074008401f886e2c94578841d0b05005600883930b05004600a8007067600440cf84a1001d0056003833b033e001c060801f0942005200fc0070182063413e4007803e001c002401786c2005a017c35f002d00b61b1801680530da400b402780de005a012c36d002d008e1e78016800b00141124021800a026200fc00503690056002810e802700144044011800a2222007c0050efd002e0028762800f11ec00b4005800e002c038854d000e001429e400180660002005c011001e004400580070006014c1f280030022002c575829b035e2d92008c48b163a110c008848b085a12c4586841a801700340084007802213b4008800d002a001c19e801102020cdc00180c115d6004c0ca800b004207dc0a08111027e1a342108acd003d0086003833d000603045758013000e004419e8337082e06c4538828c8027001c060801103b20014040802500fa189458a8593097e12dc0094015800e004400c83e509da045c08889d90017040405540078022012c00c80c1000a00540058215000e131a00ac00500c9002e00283ae800f178c2b6803c800b10dc00d8003000a00bc24f8007000a00bc0518015093e0084361860700161b42010c0050146012c2f1856d142a0056002802f093e1d1c0c986c0800f1cc40c986bc800b001424f80c7000a0ab4014804b006a00dc16e4005800a127c3b28437000a06640134005893e001401681990e8d0016001849f0052076400a80050e6209140118006802b137424f80290096178452781d9006a15b41458ad90b0e070c0df80390eba025c01880f70c36185c010800711ae008400383e10cf211bc00a82fd032e015201bc56d086e0a2c56c8039042900d621b85e30096003a018c49f0e8e1d8414585dc805f127c365875d005a028c02585e30afa15b4001803704521e02008c00f033e003c245842b155e1a2c02b400f8052005c001800f0cea1fac3d184e10512218c27985e30bc217ac2db8a4f0b82) (ReplayFast.packedGroup 1 0x3002a0034000800709d211dc002800b00b20c1c009802b13ce10f450d833d0022003c0128017122628740fd81e680030004001c00d0035)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17358 : (runProg 6 (evenMask 217) (s17358,get4 s17358 0) p17358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h108 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have good : Claims4 f s17358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5492 u112 112) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1005 84),Z7613,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R (R Z2318 u46 46) u61 61),(R Z3927 u100 100)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5697 u100 100) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u120 (R u84 Z1221 84) 120),(R (R Z2689 u20 20) u56 56),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u65 Z424 65),Z6816,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1572,Z3318,(R Z4983 u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z6999 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u117 Z1914 117),Z3596,(R (R Z5297 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5526 u93 93) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1022 84),(R Z7739 u28 28),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R (R Z2451 u112 112) u127 127),Z4221⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1288,(R u62 (R u54 Z2792 54) 62),(R Z4656 u112 112)⟩,⟨⟨(R u12 Z499 12),Z6848,(R u12 Z499 12),(R u12 Z499 12)⟩,(R u65 Z1689 65),Z3380,Z5030⟩,⟨⟨(R u1 Z814 1),Z7090,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1977,Z3651,(R (R Z5345 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7798,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2584 u58 58),(R Z4315 u93 93)⟩,⟨⟨(R u71 Z327 71),Z6742,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1364 u28 28),(R u128 (R u120 Z2921 120) 128),(R Z4923 u93 93)⟩,⟨⟨Z632,Z6875,Z632,Z632⟩,(R u106 Z1758 106),Z3447,(R Z5215 u112 112)⟩,⟨⟨Z882,Z7172,Z882,Z882⟩,(R u71 Z2018 71),Z3762,Z5391⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5631 u96 96) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),Z2652,(R (R Z4395 u93 93) u112 112)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z6771,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,Z1391,(R u57 Z3022 57),(R Z4950 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6896,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1824,Z3545,(R Z5242 u96 96)⟩,⟨⟨Z932,(R Z7491 u28 28),Z932,Z932⟩,(R u57 Z2100 57),Z3858,(R (R Z5429 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5508 u124 124) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1010 84),Z7658,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z4094 u112 112)⟩,⟨⟨Z269,(R (R Z5736 u112 112) u124 124),Z269,Z269⟩,(R u57 Z1239 57),(R u120 (R u84 Z2699 84) 120),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z440,Z6831,Z440,Z440⟩,(R (R (R Z1602 u93 93) u96 96) u127 127),Z3326,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u16 Z761 16),Z7025,(R u16 Z761 16),(R u16 Z761 16)⟩,Z1928,Z3615,(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5536 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),(R Z7746 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u121 Z2535 121),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z310 7),Z6715,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1317,(R (R Z2848 u53 53) u56 56),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R Z540 u76 76),Z6854,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u65 Z1704 65),Z3386,Z5042⟩,⟨⟨(R u65 Z840 65),Z7106,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),Z3670,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5592 u96 96) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R (R Z2608 u118 118) u122 122),Z4327⟩,⟨⟨(R u71 Z331 71),Z6747,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1369,(R u120 (R Z2927 u118 118) 120),Z4929⟩,⟨⟨(R Z649 u93 93),Z6883,(R Z649 u93 93),(R Z649 u93 93)⟩,Z1771,Z3489,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u84 Z892 84),(R Z7248 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2023 71),Z3795,(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5638 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2658,(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u71 Z364 71),Z6793,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1443 u76 76) u96 96) u124 124),(R u121 (R u107 Z3058 107) 121),(R Z4954 u100 100)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z6922 u28 28),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,Z1831,Z3550,(R (R Z5251 u100 100) u112 112)⟩,⟨⟨Z943,(R Z7568 u28 28),Z943,Z943⟩,(R u108 (R u107 Z2221 107) 108),Z3862,(R (R Z5436 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5514 u93 93) u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1014 84),Z7703,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z2401,Z4104⟩,⟨⟨Z289,(R (R Z5752 u124 124) u127 127),Z289,Z289⟩,(R u57 Z1253 57),(R u117 Z2761 117),Z4535⟩,⟨⟨(R u106 Z473 106),Z6838,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u16 Z1614 16),Z3339,(R Z4996 u100 100)⟩,⟨⟨(R u16 Z773 16),Z7046,(R u16 Z773 16),(R u16 Z773 16)⟩,(R Z1946 u46 46),Z3632,(R (R Z5328 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5564 u93 93) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z7753 u28 28),Z1077,Z1077⟩,(R u121 (R u117 Z2544 117) 121),(R Z4263 u96 96)⟩,⟨⟨(R u71 Z318 71),Z6731,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1339 u94 94) u122 122),(R u120 (R u117 Z2854 117) 120),(R Z4688 u124 124)⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z6860,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,(R Z1734 u42 42),Z3425,(R Z5195 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z7132 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),Z3691,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5600 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),Z2620,(R Z4368 u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z6754 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1375,(R u57 Z2947 57),(R Z4936 u127 127)⟩,⟨⟨(R u16 Z653 16),Z6888,(R u16 Z653 16),(R u16 Z653 16)⟩,(R Z1790 u43 43),Z3501,(R Z5229 u93 93)⟩,⟨⟨(R u84 Z902 84),Z7265,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2048,Z3822,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5646 u96 96) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1175 71),Z2662,(R Z4426 u96 96)⟩,⟨⟨(R Z386 u80 80),Z6805,(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R Z1471 u30 30) u61 61),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u7 Z719 7),Z6957,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1893,Z3570,(R Z5261 u112 112)⟩,⟨⟨Z969,(R Z7590 u28 28),Z969,Z969⟩,(R u108 (R u107 Z2225 107) 108),Z3868,(R (R Z5442 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z7725,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R Z2423 u43 43),(R Z4203 u96 96)⟩,⟨⟨Z294,(R Z5838 u112 112),Z294,Z294⟩,(R u121 Z1271 121),(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4650 u112 112)⟩,⟨⟨(R u106 Z485 106),(R Z6843 u28 28),(R u106 Z485 106),(R u106 Z485 106)⟩,(R u1 Z1666 1),Z3359,Z5006⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z7058 u28 28),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,(R (R Z1971 u110 110) u118 118),Z3644,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u54 Z1089 54),Z7774,(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u54 Z2567 54),Z4291⟩,⟨⟨(R u71 Z322 71),Z6737,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1358,(R u120 Z2911 120),(R Z4704 u124 124)⟩,⟨⟨Z620,Z6866,Z620,Z620⟩,(R u106 Z1746 106),Z3437,Z5202⟩,⟨⟨(R u65 Z856 65),Z7158,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2010 71),Z3750,Z5367⟩⟩,⟨⟨⟨Z88,(R (R Z5607 u96 96) u127 127),Z88,Z88⟩,(R u7 Z1146 7),Z2637,(R Z4391 u93 93)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z6759,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,Z1386,(R u121 Z2962 121),Z4941⟩,⟨⟨Z683,Z6892,Z683,Z683⟩,(R Z1814 u100 100),Z3517,(R Z5236 u96 96)⟩,⟨⟨(R u84 Z906 84),Z7276,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2055 u56 56),Z3830,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5688 u100 100) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1205 u20 20) u56 56),Z2668,(R Z4450 u96 96)⟩,⟨⟨(R u1 Z398 1),Z6811,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1560,(R (R Z3232 u61 61) u64 64),(R Z4973 u93 93)⟩,⟨⟨(R u7 Z725 7),Z6990,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u117 Z1900 117),Z3579,(R Z5267 u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z7595 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u107 (R Z2241 u105 105) 107),Z3882,(R Z5457 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5493 u112 112) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1006 84),Z7641,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R (R Z2319 u46 46) u61 61),(R Z3947 u112 112)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5701 u100 100) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u120 Z1224 120),(R Z2690 u20 20),(R Z4491 u100 100)⟩,⟨⟨(R u65 Z427 65),Z6817,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1574,Z3319,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨(R u71 Z749 71),Z7002,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1919,Z3611,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z7741 u28 28),Z1023,Z1023⟩,(R u16 Z2463 16),(R Z4227 u112 112)⟩,⟨⟨(R u7 Z304 7),(R (R Z5862 u124 124) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2825,(R (R Z4665 u112 112) u124 124)⟩,⟨⟨(R Z519 u43 43),Z6849,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u65 Z1692 65),Z3382,(R Z5036 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z7097 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1981 7),Z3661,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5587 u96 96) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7801,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2596,(R Z4319 u96 96)⟩,⟨⟨(R u71 Z328 71),Z6743,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1365 u28 28),(R u128 (R u120 Z2922 120) 128),(R Z4924 u96 96)⟩,⟨⟨Z638,Z6876,Z638,Z638⟩,(R Z1761 u100 100),Z3454,Z5216⟩,⟨⟨Z884,(R Z7217 u28 28),Z884,Z884⟩,(R u71 Z2019 71),Z3763,Z5392⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5632 u96 96) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),Z2655,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u7 Z344 7),Z6772,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1392,(R u57 Z3029 57),(R Z4951 u127 127)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z6898,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,Z1825,Z3546,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R Z938 u20 20),Z7510,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 (R u106 Z2177 106) 108),Z3859,(R (R Z5431 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1011 84),Z7680,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z4100⟩,⟨⟨Z270,(R (R Z5737 u112 112) u127 127),Z270,Z270⟩,(R u57 Z1242 57),(R u120 (R u84 Z2705 84) 120),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z446,Z6832,Z446,Z446⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),Z3328,(R Z4991 u100 100)⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z7029,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,Z1931,Z3616,Z5321⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5540 u93 93) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z7747 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 (R u117 Z2538 117) 121),Z4255⟩,⟨⟨(R u7 Z315 7),Z6723,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1322,(R Z2850 u56 56),Z4674⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z6856,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,(R Z1706 u105 105),Z3388,(R Z5045 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z7108 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),Z3672,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5593 u96 96) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1132 7),(R (R Z2612 u118 118) u122 122),(R Z4341 u112 112)⟩,⟨⟨(R u71 Z332 71),Z6748,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1370,(R u57 Z2941 57),(R Z4930 u112 112)⟩,⟨⟨(R Z650 u93 93),Z6884,(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z1787 u43 43),Z3491,(R Z5224 u93 93)⟩,⟨⟨(R u84 Z894 84),(R Z7249 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2030,Z3799,(R Z5398 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5641 u96 96) u124 124),Z141,Z141⟩,(R u71 Z1171 71),Z2659,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u71 Z366 71),Z6798,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1461,(R u121 Z3059 121),Z4955⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z6924,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,Z1834,Z3563,(R Z5252 u100 100)⟩,⟨⟨(R u84 Z945 84),(R Z7578 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u108 (R u107 Z2222 107) 108),Z3863,(R Z5437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5515 u93 93) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1015 84),Z7705,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2404,(R Z4115 u124 124)⟩,⟨⟨Z290,(R (R Z5822 u112 112) u127 127),Z290,Z290⟩,(R u57 Z1254 57),(R u117 Z2764 117),(R Z4547 u124 124)⟩,⟨⟨(R u106 Z476 106),(R Z6839 u28 28),(R u106 Z476 106),(R u106 Z476 106)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3341,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u16 Z774 16),Z7048,(R u16 Z774 16),(R u16 Z774 16)⟩,Z1951,Z3633,(R (R Z5333 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5566 u93 93) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z7761 u28 28),Z1079,Z1079⟩,(R u121 (R u117 Z2550 117) 121),(R Z4266 u100 100)⟩,⟨⟨(R u71 Z319 71),Z6732,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1340 u94 94) u122 122),(R u120 (R u117 Z2855 117) 120),(R Z4691 u127 127)⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z6861,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,Z1735,Z3427,(R Z5196 u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z7134 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1996 7),Z3692,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5601 u96 96) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1141 7),Z2623,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z6756,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,Z1379,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4937⟩,⟨⟨(R u16 Z654 16),Z6889,(R u16 Z654 16),(R u16 Z654 16)⟩,(R Z1791 u43 43),Z3503,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u84 Z903 84),Z7267,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2052,Z3823,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5652 u96 96) u124 124) u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1182,Z2663,(R (R Z4442 u96 96) u112 112)⟩,⟨⟨Z387,Z6807,Z387,Z387⟩,(R (R Z1472 u30 30) u61 61),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z6961 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1894 u53 53),Z3572,Z5262⟩,⟨⟨(R u84 Z997 84),(R Z7591 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u107 Z2233 107),Z3875,(R Z5443 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5521 u93 93) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),(R Z7733 u28 28),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2425,(R Z4204 u96 96)⟩,⟨⟨Z295,(R (R Z5841 u112 112) u124 124),Z295,Z295⟩,(R u121 Z1276 121),(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4652 u112 112)⟩,⟨⟨(R u106 Z486 106),(R Z6845 u28 28),(R u106 Z486 106),(R u106 Z486 106)⟩,(R u1 Z1672 1),Z3372,(R Z5010 u124 124)⟩,⟨⟨(R u16 Z778 16),Z7060,(R u16 Z778 16),(R u16 Z778 16)⟩,(R (R Z1974 u110 110) u118 118),Z3645,(R (R Z5340 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5575 u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z7777,Z1103,Z1103⟩,(R u54 Z2573 54),Z4295⟩,⟨⟨(R u71 Z324 71),(R Z6738 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1361,(R u128 (R u120 Z2912 120) 128),(R Z4707 u127 127)⟩,⟨⟨Z621,Z6867,Z621,Z621⟩,(R u106 Z1755 106),Z3443,(R Z5207 u127 127)⟩,⟨⟨Z859,Z7161,Z859,Z859⟩,(R u71 Z2012 71),Z3754,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5625 u96 96) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),Z2643,(R Z4392 u93 93)⟩,⟨⟨(R u7 Z340 7),Z6761,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1388,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4944⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6893,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,Z1819,Z3519,(R Z5239 u96 96)⟩,⟨⟨Z910,Z7285,Z910,Z910⟩,(R u120 Z2059 120),Z3833,(R (R Z5424 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1206 u56 56),Z2669,(R Z4451 u96 96)⟩,⟨⟨(R u65 Z415 65),Z6812,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1566,(R (R Z3233 u61 61) u64 64),(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z6992 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u117 Z1903 117),Z3589,(R Z5290 u124 124)⟩,⟨⟨(R u84 Z1002 84),(R Z7596 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2295,Z3883,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5498 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z7643 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2320 u46 46) u61 61),Z3955⟩,⟨⟨Z267,(R Z5730 u124 124),Z267,Z267⟩,(R u120 (R u84 Z1227 84) 120),(R u120 Z2693 120),(R Z4495 u100 100)⟩,⟨⟨(R u65 Z430 65),(R Z6829 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1600 u93 93) u96 96),Z3321,(R Z4985 u96 96)⟩,⟨⟨(R u71 Z751 71),Z7004,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1924,Z3613,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5534 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z7742 u28 28),Z1044,Z1044⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4232⟩,⟨⟨(R u7 Z306 7),Z6713,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2842,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u107 Z535 107),Z6851,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1695 65),Z3384,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u1 Z823 1),Z7102,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),Z3663,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5590 u96 96) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7810,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2602,(R Z4320 u96 96)⟩,⟨⟨(R u71 Z329 71),Z6745,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1366 u28 28),(R u120 Z2923 120),(R Z4925 u100 100)⟩,⟨⟨(R Z646 u93 93),Z6877,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1765,Z3472,(R Z5221 u127 127)⟩,⟨⟨(R Z887 u20 20),Z7239,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2021 71),Z3776,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2656,(R Z4399 u93 93)⟩,⟨⟨(R u71 Z361 71),Z6774,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1393,(R u57 Z3031 57),(R Z4952 u93 93)⟩,⟨⟨Z705,Z6899,Z705,Z705⟩,Z1828,Z3547,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R Z940 u20 20),Z7520,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3860,(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5510 u93 93) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1012 84),(R Z7688 u28 28),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R (R Z2345 u110 110) u125 125),Z4102⟩,⟨⟨Z271,(R Z5742 u127 127),Z271,Z271⟩,(R u57 Z1245 57),(R u117 Z2757 117),(R Z4526 u112 112)⟩,⟨⟨(R u12 Z452 12),Z6834,(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R Z1604 u96 96) u127 127),Z3333,(R Z4994 u100 100)⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z7040,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,Z1937,Z3619,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5541 u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z7749 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u121 Z2541 121),(R Z4259 u93 93)⟩,⟨⟨(R u7 Z316 7),Z6725,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1336 u94 94) u122 122),(R Z2851 u53 53),Z4675⟩,⟨⟨(R u12 Z548 12),Z6857,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1712,Z3390,(R Z5046 u127 127)⟩,⟨⟨(R u65 Z845 65),Z7123,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),Z3689,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),Z2613,Z4347⟩,⟨⟨(R u71 Z333 71),Z6751,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1372,(R u57 Z2945 57),Z4931⟩,⟨⟨(R Z651 u93 93),Z6885,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1788,Z3498,(R Z5227 u93 93)⟩,⟨⟨Z899,(R Z7254 u28 28),Z899,Z899⟩,Z2035,Z3818,(R (R Z5401 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5642 u96 96) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u71 Z1172 71),Z2660,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u71 Z367 71),Z6799,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1469 u30 30) u61 61),(R u121 (R u107 Z3060 107) 121),Z4960⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z6925,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,Z1837,Z3564,(R Z5253 u100 100)⟩,⟨⟨(R u84 Z950 84),(R Z7588 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u108 (R u107 Z2223 107) 108),Z3864,(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5516 u93 93) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),Z7707,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2409,(R Z4199 u93 93)⟩,⟨⟨Z291,Z5823,Z291,Z291⟩,(R u121 Z1265 121),(R (R (R u117 Z2766 117) u118 118) u125 125),Z4631⟩,⟨⟨Z483,(R Z6840 u28 28),Z483,Z483⟩,Z1659,Z3351,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z7050,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,Z1957,Z3641,(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5567 u93 93) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z7769,Z1082,Z1082⟩,(R u121 (R u117 Z2551 117) 121),(R Z4285 u112 112)⟩,⟨⟨(R u71 Z320 71),Z6734,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1341,(R u128 (R u120 Z2909 120) 128),(R Z4702 u124 124)⟩,⟨⟨Z599,Z6862,Z599,Z599⟩,(R Z1736 u42 42),Z3428,Z5197⟩,⟨⟨(R u65 Z853 65),Z7143,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1997 7),Z3696,Z5365⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5602 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1143 7),Z2632,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u7 Z337 7),Z6757,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1381,(R u121 Z2955 121),(R Z4939 u96 96)⟩,⟨⟨(R u16 Z663 16),Z6890,(R u16 Z663 16),(R u16 Z663 16)⟩,(R u107 Z1802 107),Z3505,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u84 Z904 84),Z7270,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2053 u56 56),Z3824,(R (R Z5417 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5680 u100 100) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1184,Z2664,(R Z4445 u96 96)⟩,⟨⟨(R u1 Z392 1),(R Z6808 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1554,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4968 u93 93)⟩,⟨⟨(R u7 Z722 7),Z6962,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1897 u53 53),Z3574,Z5263⟩,⟨⟨(R u84 Z998 84),(R Z7592 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u107 Z2234 107),Z3880,(R (R Z5447 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5524 u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),(R Z7734 u28 28),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R Z2426 u43 43),(R Z4205 u100 100)⟩,⟨⟨Z296,(R (R Z5842 u112 112) u127 127),Z296,Z296⟩,(R u121 Z1277 121),(R u62 (R u54 Z2789 54) 62),(R Z4654 u112 112)⟩,⟨⟨(R Z487 u76 76),(R Z6846 u28 28),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u1 Z1674 1),Z3373,(R Z5011 u127 127)⟩,⟨⟨(R u16 Z782 16),Z7061,(R u16 Z782 16),(R u16 Z782 16)⟩,(R (R Z1975 u110 110) u118 118),Z3647,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5576 u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z7780,Z1105,Z1105⟩,Z2576,(R Z4307 u124 124)⟩,⟨⟨(R u71 Z325 71),Z6739,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1362 u28 28),(R u128 (R u120 Z2913 120) 128),Z4921⟩,⟨⟨Z625,Z6868,Z625,Z625⟩,(R u106 Z1756 106),Z3445,(R Z5208 u93 93)⟩,⟨⟨Z864,Z7165,Z864,Z864⟩,(R u71 Z2013 71),Z3756,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5626 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),Z2645,(R (R Z4393 u93 93) u112 112)⟩,⟨⟨(R u7 Z341 7),Z6762,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1389,(R u57 Z3019 57),(R Z4945 u112 112)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z6894,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,Z1821,Z3521,(R (R Z5240 u96 96) u112 112)⟩,⟨⟨Z915,(R Z7322 u28 28),Z915,Z915⟩,(R u120 Z2072 120),Z3835,(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1207 u20 20) u56 56),Z2674,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u65 Z418 65),Z6813,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1569,(R (R Z3234 u61 61) u64 64),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6993 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u117 Z1905 117),Z3591,(R Z5292 u112 112)⟩,⟨⟨(R u84 Z1003 84),Z7605,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2310,Z3886,(R Z5463 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5502 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R Z7650 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2336,Z4053⟩,⟨⟨Z268,(R Z5732 u112 112),Z268,Z268⟩,Z1235,(R u84 Z2696 84),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R Z436 u105 105),Z6830,(R Z436 u105 105),(R Z436 u105 105)⟩,(R (R (R Z1601 u93 93) u96 96) u127 127),Z3322,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R Z754 u80 80),Z7007,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1925,Z3614,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5535 u93 93) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u53 53),(R Z7743 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u57 Z2509 57),Z4235⟩,⟨⟨(R u7 Z309 7),Z6714,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2843,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u107 Z538 107),Z6853,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1698 65),Z3385,(R (R Z5041 u112 112) u127 127)⟩,⟨⟨(R u1 Z828 1),Z7105,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1986 7),Z3668,(R (R Z5350 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5591 u96 96) u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7825,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2607 u118 118) u122 122),(R Z4322 u100 100)⟩,⟨⟨(R u71 Z330 71),Z6746,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1368,(R u128 (R u120 Z2924 120) 128),Z4926⟩,⟨⟨Z647,Z6882,Z647,Z647⟩,Z1768,Z3475,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R u84 Z891 84),Z7246,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2022 71),Z3789,(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2657,(R Z4403 u93 93)⟩,⟨⟨(R u71 Z363 71),Z6776,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1422 84),(R u57 Z3033 57),(R Z4953 u96 96)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z6900,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,Z1830,Z3548,(R Z5247 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z7522 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 (R u107 Z2220 107) 108),Z3861,(R Z5435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5513 u93 93) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),(R Z7695 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z4103⟩,⟨⟨Z287,(R Z5746 u127 127),Z287,Z287⟩,(R u57 Z1248 57),(R u117 Z2758 117),Z4532⟩,⟨⟨Z472,Z6837,Z472,Z472⟩,(R (R Z1605 u93 93) u127 127),Z3337,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u16 Z772 16),(R Z7043 u28 28),(R u16 Z772 16),(R u16 Z772 16)⟩,(R u54 Z1940 54),Z3620,(R (R Z5327 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5560 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z7752 u28 28),Z1076,Z1076⟩,(R u121 Z2542 121),(R Z4261 u96 96)⟩,⟨⟨(R u7 Z317 7),Z6726,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1337 u94 94) u122 122),(R u120 (R u117 Z2852 117) 120),(R Z4687 u124 124)⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z6858,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,Z1724,Z3424,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z7128 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),Z3690,(R (R Z5356 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1137 7),Z2619,Z4350⟩,⟨⟨Z334,Z6753,Z334,Z334⟩,Z1373,(R u57 Z2946 57),(R Z4935 u124 124)⟩,⟨⟨Z652,Z6887,Z652,Z652⟩,(R Z1789 u43 43),Z3500,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R u84 Z901 84),Z7263,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2041,Z3821,(R (R Z5402 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5645 u96 96) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u71 Z1174 71),Z2661,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R u71 Z370 71),Z6801,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1470 u30 30) u61 61),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4965 u127 127)⟩,⟨⟨(R u7 Z716 7),Z6927,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1871,Z3566,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z7589 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u107 Z2224 107) 108),Z3866,(R (R Z5441 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z7713,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2411,(R Z4201 u96 96)⟩,⟨⟨Z293,(R Z5826 u124 124),Z293,Z293⟩,(R u121 Z1270 121),(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4649 u112 112)⟩,⟨⟨(R u106 Z484 106),(R Z6841 u28 28),(R u106 Z484 106),(R u106 Z484 106)⟩,(R u1 Z1663 1),Z3353,(R Z5005 u112 112)⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z7051,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,Z1963,Z3642,(R Z5335 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z7771,Z1088,Z1088⟩,Z2560,(R Z4287 u112 112)⟩,⟨⟨(R u71 Z321 71),Z6735,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1355,(R u120 Z2910 120),(R Z4703 u124 124)⟩,⟨⟨Z609,Z6864,Z609,Z609⟩,(R u106 Z1743 106),Z3430,(R Z5201 u112 112)⟩,⟨⟨(R u65 Z854 65),Z7150,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2007 71),Z3735,(R Z5366 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5606 u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1145 7),Z2635,(R Z4379 u93 93)⟩,⟨⟨(R u7 Z338 7),Z6758,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1385,(R u121 Z2957 121),(R Z4940 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6891 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u107 Z1808 107),Z3506,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R u84 Z905 84),Z7273,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2054 u56 56),Z3825,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5687 u100 100) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1203 u20 20),Z2666,(R Z4447 u96 96)⟩,⟨⟨(R u1 Z396 1),Z6810,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1557,Z3231,(R (R Z4972 u93 93) u112 112)⟩,⟨⟨(R u7 Z723 7),Z6980,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1899,Z3575,(R Z5266 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z7594 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u107 Z2235 107),Z3881,(R (R Z5453 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),(R Z7736 u28 28),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u107 Z2438 107),Z4212⟩,⟨⟨Z298,(R (R Z5845 u112 112) u124 124),Z298,Z298⟩,(R Z1282 u93 93),(R u62 (R u54 Z2790 54) 62),(R Z4655 u112 112)⟩,⟨⟨(R u12 Z496 12),(R Z6847 u28 28),(R u12 Z496 12),(R u12 Z496 12)⟩,(R u1 Z1675 1),Z3375,(R Z5029 u112 112)⟩,⟨⟨Z811,Z7063,Z811,Z811⟩,(R (R Z1976 u110 110) u118 118),Z3649,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5580 u93 93) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z7789,Z1108,Z1108⟩,(R u54 Z2579 54),(R Z4311 u127 127)⟩,⟨⟨(R u71 Z326 71),Z6741,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1363 u28 28),(R u120 Z2914 120),Z4922⟩,⟨⟨Z626,Z6869,Z626,Z626⟩,Z1757,Z3446,(R Z5209 u96 96)⟩,⟨⟨Z873,Z7170,Z873,Z873⟩,(R u71 Z2016 71),Z3760,(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5630 u96 96) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),Z2651,(R (R Z4394 u93 93) u112 112)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z6763,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,Z1390,(R u57 Z3020 57),Z4946⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6895,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z1822,Z3525,(R Z5241 u96 96)⟩,⟨⟨Z917,(R Z7333 u28 28),Z917,Z917⟩,(R (R Z2078 u100 100) u112 112),Z3854,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5696 u100 100) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u120 Z1212 120),Z2680,(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u65 Z421 65),Z6815,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1571,(R (R Z3235 u61 61) u64 64),(R Z4980 u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z6995 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u117 Z1909 117),Z3593,(R (R Z5296 u112 112) u124 124)⟩,⟨⟨(R u84 Z1004 84),Z7607,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2316 u46 46) u61 61),Z3899,Z5482⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17358 ok17358)
