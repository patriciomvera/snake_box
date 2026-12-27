import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s25597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981894675969933323) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 7822320312737077985344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513254010252492816) (lf 1044943977549987910) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121147447)) (node (node (lf 81605370723245044590002182) (lf 1053944574500093992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1117009263874195540) (lf 864788446912544912) (lf 864788446912544912)) (lf 51133398278219) (lf 3211543)) (node (node (lf 1777813) (lf 7379562415175108132908) (lf 1777813) (lf 1777813)) (node (lf 34638576148511) (lf 1103473178103300116) (lf 34638576148511) (lf 34638576148511)) (lf 55531981545509) (lf 3244369)) (node (node (lf 15100813457) (lf 9150485880549023481910) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 134703328395332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 109412288176132714901618730) (lf 3441021))) (node (node (node (lf 1597587) (lf 125353654517846) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1026926274868330560) (lf 97318390292645) (lf 97318390292645)) (lf 981901281160872082) (lf 1121531563521933528)) (node (node (lf 3288604689) (lf 1117002666804314152) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 1008926169741606998) (lf 20669825044) (lf 20669825044)) (lf 6510321755) (lf 3408169)) (node (node (lf 120409073901723) (lf 9150485875051465343020) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 1103472078994309146) (lf 12819292319) (lf 12819292319)) (lf 61029942616135) (lf 3359067)) (node (node (lf 15235080355) (lf 8634058111277509328950) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 7453178237092054122508) (lf 57730333745223) (lf 57730333745223)) (lf 1958123) (lf 126450682626059))) (node (node (node (lf 13221666949) (lf 1117018059967332359) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 9150639008433912496192) (lf 4228259887) (lf 4228259887)) (lf 1098997070629994644) (lf 16510730462)) (node (node (lf 14161191059) (lf 1035947767908483112) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 9150593986731289870426) (lf 12953526455) (lf 12953526455)) (lf 1008928926708908190) (lf 3473717)) (node (node (lf 2214846487) (lf 8486484153190006341676) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1103475378200330276) (lf 4765294659) (lf 4765294659)) (lf 8781695141208057757862) (lf 3506533)) (node (node (lf 125355869642914) (lf 8486367067296275890234) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 765696604417376282) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1949928) (lf 1026920777309929483))) (node (node (node (lf 1663115) (lf 1026915279751708712) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 8634058121173113978952) (lf 16040452263) (lf 16040452263)) (lf 53332287332425) (lf 3178765)) (node (node (lf 10256632915856606773254) (lf 819749695953223724) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 9150639029324633423974) (lf 855787295844221098) (lf 855787295844221098)) (lf 7181475939) (lf 3408193)) (node (node (lf 14966841503) (lf 8264979114614571089974) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1103509463195516966) (lf 55531042054213) (lf 55531042054213)) (lf 136904835916005) (lf 3424627)) (node (node (lf 10920940892388331929636) (lf 9150539925943575281722) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695823) (lf 8781695104366632828964) (lf 1695823) (lf 1695823)) (lf 2007267) (lf 1026922976333217803)))) (node (node (node (node (lf 155659) (lf 116557561380948) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 8412616123096857378880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728595) (lf 2040055)) (node (node (lf 1695889) (lf 981890277923356712) (lf 1695889) (lf 1695889)) (node (lf 417827) (lf 8634058127770183745620) (lf 417827) (lf 417827)) (lf 104576584825608357357961242) (lf 3162395)) (node (node (lf 14564139169) (lf 8265006130714777223212) (lf 14564139169) (lf 14564139169)) (node (lf 106115691405471) (lf 1103500665894404116) (lf 106115691405471) (lf 106115691405471)) (lf 13134568226422340206660) (lf 3277139)) (node (node (lf 15101075617) (lf 8412670160794827784246) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 1103500669249847366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857656139978) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1026940568519524363) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 8412697187890150195264) (lf 95119232770189) (lf 95119232770189)) (lf 46734814781461) (lf 1007707)) (node (node (lf 10805715085) (lf 1026937269984591912) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 1117012562409111638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690034775) (lf 3244331)) (node (node (lf 10403094669) (lf 8412670155297269645356) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028256) (lf 1103509462390210586) (lf 175926223028256) (lf 175926223028256)) (lf 61029808136231) (lf 3490139)) (node (node (lf 1351717) (lf 9150593966940080570422) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 7453250294686092181516) (lf 119310502125765) (lf 119310502125765)) (lf 16040911055) (lf 954857684640038923))) (node (node (node (lf 581639) (lf 1117019159478976523) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 8412670170690432434248) (lf 7449468971) (lf 7449468971)) (lf 47834326425623) (lf 135255903944894)) (node (node (lf 7748434236364146507923) (lf 1035951066443415592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8634112174264247173210) (lf 136352328261814) (lf 136352328261814)) (lf 53332689952801) (lf 3408183)) (node (node (lf 4228112411) (lf 8486511174787770613804) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1103490771363348516) (lf 5033746499) (lf 5033746499)) (lf 1908841) (lf 3457383)) (node (node (lf 56628540203047) (lf 8043681238323460374586) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246211) (lf 828753601639006240) (lf 15772246211) (lf 15772246211)) (lf 1900720) (lf 1116992771199516683))) (node (node (node (lf 1206988890464952330) (lf 900819985864507432) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 35737416622121) (lf 8634085142770878251080) (lf 35737416622121) (lf 35737416622121)) (lf 12691792317210438565960) (lf 3326221)) (node (node (lf 12282159251) (lf 8486322023603420708908) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 1103466580496564236) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504023779) (lf 3227973)) (node (node (lf 1297071879269629968) (lf 7822284278442500816950) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125907571876035) (lf 1103512761998884906) (lf 125907571876035) (lf 125907571876035)) (lf 16712016101) (lf 3375481)) (node (node (lf 58827831877675) (lf 1116994970223034426) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 882806693175001126) (lf 7449747535) (lf 7449747535)) (lf 2023635) (lf 1116994971498381370)))) (node (node (node (node (lf 1138821) (lf 1035944469373550603) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 8043735284817523802176) (lf 24741897609229) (lf 24741897609229)) (lf 5839151171) (lf 2023607)) (node (node (lf 1433759) (lf 1053947873035026472) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 8634085149367948017748) (lf 12282388643) (lf 12282388643)) (lf 122610245066955) (lf 3178785)) (node (node (lf 10404224882845061103626) (lf 9150449846254446313516) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575607) (lf 1103473178237517846) (lf 12953575607) (lf 12953575607)) (lf 13134568226422339960868) (lf 3473749)) (node (node (lf 2885984291) (lf 981884780365398070) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278210) (lf 134704670638160) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7315742821) (lf 105557411561483))) (node (node (node (lf 4630814725) (lf 1117012563684425818) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 8486511185782886891584) (lf 103915728511117) (lf 103915728511117)) (lf 51132995510293) (lf 893021)) (node (node (lf 11879587985) (lf 119852807929896) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 1117015860944044118) (lf 105015777091751) (lf 105015777091751)) (lf 12913153249393756454942) (lf 3391789)) (node (node (lf 12684796045) (lf 981879282807259180) (lf 12684796045) (lf 12684796045)) (node (lf 106115691323553) (lf 1103489671583268896) (lf 106115691323553) (lf 106115691323553)) (lf 108203214782563297027211302) (lf 3342687)) (node (node (lf 55528357437477) (lf 8634112154473037873206) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 7969885229540465754124) (lf 15638012103) (lf 15638012103)) (lf 16040943847) (lf 1026915282369413164))) (node (node (node (lf 1138699) (lf 819749693805658152) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1008916274136924232) (lf 11879702699) (lf 11879702699)) (lf 103367511405016791359471638) (lf 3260675)) (node (node (lf 1243039678052057092) (lf 1053967664244621352) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11585104751532957909018) (lf 8634103170363527299168) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 12986944728738332016672) (lf 3391803)) (node (node (lf 10805829787) (lf 8634103141776224976940) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 134702523793446) (lf 15235326147) (lf 15235326147)) (lf 66527500755017) (lf 3457387)) (node (node (lf 127005875298467) (lf 8633977048683239768122) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 7969759141945038684196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974899) (lf 900822184887795723))) (node (node (node (lf 11611021453) (lf 1026920777309929512) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 9150611991234194735176) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564368585) (lf 3260687)) (node (node (lf 1237141) (lf 7379535393577343860780) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 134702523580428) (lf 12953559213) (lf 12953559213)) (lf 15772475619) (lf 3211591)) (node (node (lf 15100813471) (lf 8633941017687197483062) (lf 15100813471) (lf 15100813471)) (node (lf 14295834821) (lf 134703463465030) (lf 14295834821) (lf 14295834821)) (lf 1117020816129425608) (lf 3473785)) (node (node (lf 129204361732267) (lf 8412724206189379584058) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 972878685722574886) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 1008911876090232843)))) (node (node (node (node (lf 1204363) (lf 119852807929867) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 8634031095177303195712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14295916739) (lf 206716307161192)) (node (node (lf 1187857) (lf 1008916274136809512) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 9150611997831264501844) (lf 837769598262853778) (lf 837769598262853778)) (lf 122060489244874) (lf 3326241)) (node (node (lf 14698143899) (lf 8265042159511796252716) (lf 14698143899) (lf 14698143899)) (node (lf 12819325111) (lf 134700241387542) (lf 12819325111) (lf 12819325111)) (lf 1099005867797004452) (lf 3424599)) (node (node (lf 12013838499) (lf 1053942375477067830) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1103509466550960216) (lf 1646665) (lf 1646665)) (lf 61030076833871) (lf 119852807553035))) (node (node (node (lf 1613957) (lf 1117015862219309152) (lf 1613957) (lf 1613957)) (node (lf 846773498580074636) (lf 8634103152771341254720) (lf 846773498580074636) (lf 846773498580074636)) (lf 1098997070630109380) (lf 16577847519)) (node (node (lf 5570207763) (lf 128649974693928) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1117021358502264918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321423) (lf 3178801)) (node (node (lf 103364428988556) (lf 1053936877918928940) (lf 103364428988556) (lf 103364428988556)) (node (lf 869299194305052832) (lf 1103503965234642976) (lf 869299194305052832) (lf 869299194305052832)) (lf 131407143526567) (lf 3375461)) (node (node (lf 88255274378863047984037892) (lf 7822284280641524072506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 6272613645666841002010) (lf 15638143177) (lf 15638143177)) (lf 16040943791) (lf 1053936880133685292))) (node (node (node (lf 614411) (lf 954857684640038952) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1117002666804428872) (lf 11745452199) (lf 11745452199)) (lf 66526426882133) (lf 3326211)) (node (node (lf 1220741) (lf 1117021358502264872) (lf 1220741) (lf 1220741)) (node (lf 103916399583387) (lf 9150639026026098540640) (lf 103916399583387) (lf 103916399583387)) (lf 123709958062240) (lf 3522875)) (node (node (lf 10671579287) (lf 9150638997438796218412) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1103500667102363686) (lf 14161633475) (lf 14161633475)) (lf 66527500738601) (lf 3342703)) (node (node (lf 126456052433063) (lf 8265096210403906191418) (lf 126456052433063) (lf 126456052433063)) (node (lf 13557596300) (lf 8560081973902582349860) (lf 13557596300) (lf 13557596300)) (lf 811059) (lf 981886979388424203))) (node (node (node (lf 1417357) (lf 900822184887795752) (lf 1417357) (lf 1417357)) (node (lf 106114751766673) (lf 1008922871206690900) (lf 106114751766673) (lf 106114751766673)) (lf 16711950553) (lf 3195157)) (node (node (lf 1777815) (lf 8264979109117012951084) (lf 1777815) (lf 1777815)) (node (lf 35738356244535) (lf 1103500665357533196) (lf 35738356244535) (lf 35738356244535)) (lf 15772442787) (lf 3342663)) (node (node (lf 1319057) (lf 8265042165009354391606) (lf 1319057) (lf 1319057)) (node (lf 15369674949) (lf 134705745166440) (lf 15369674949) (lf 15369674949)) (lf 109412288176133265261609034) (lf 3219847)) (node (node (lf 102816082649251) (lf 8634103149472806371386) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 8560181054193896308774) (lf 14966972615) (lf 14966972615)) (lf 2007253) (lf 1053947873035026443))))) (node (node (node (node (node (lf 155653) (lf 1026930675532202056) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 900825484362317888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791076880) (lf 1044953873154637912) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 7986798679)) (node (node (lf 1187979) (lf 1116994970222805032) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8265123246295321624660) (lf 1466419) (lf 1466419)) (lf 51133398278171) (lf 3227927)) (node (node (lf 14564139157) (lf 7822284272944942678060) (lf 14564139157) (lf 14564139157)) (node (lf 11732417495893935505438) (lf 134702523645972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 59930430971973) (lf 3260753)) (node (node (lf 15101075617) (lf 954863182332723254) (lf 15101075617) (lf 15101075617)) (node (lf 47834058006599) (lf 1103500669115629636) (lf 47834058006599) (lf 47834058006599)) (lf 131407411962059) (lf 3473789))) (node (node (node (lf 1597603) (lf 126450683002891) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 1035933474257289280) (lf 103915728511147) (lf 103915728511147)) (lf 1744981) (lf 1121531563521933496)) (node (node (lf 5436088337) (lf 116554004594728) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 1026940568519524438) (lf 1499191) (lf 1499191)) (lf 6241869909) (lf 3457321)) (node (node (lf 120409073868947) (lf 954857684774584364) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 1103475377529241626) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 61029942616103) (lf 3391835)) (node (node (lf 12013887651) (lf 9150566945342316298294) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 7969732107153134878732) (lf 48933703852101) (lf 48933703852101)) (lf 16040943823) (lf 136347495235595))) (node (node (node (lf 13221798021) (lf 1117018059967332363) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 954873077937373256) (lf 7449485359) (lf 7449485359)) (lf 52232775721031) (lf 16510730430)) (node (node (lf 10403111059) (lf 1053962166686400552) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 8486529214475047567450) (lf 136902151184567) (lf 136902151184567)) (lf 1843297) (lf 3506485)) (node (node (lf 4228128799) (lf 8634058105779951190060) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 134702523777060) (lf 5033730115) (lf 5033730115)) (lf 9076843046387410583718) (lf 3539301)) (node (node (lf 125355399856260) (lf 9150449853951027707962) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 8191120065332397817882) (lf 14698537163) (lf 14698537163)) (lf 15973810352) (lf 1026920779927552054))) (node (node (node (lf 1155085) (lf 1035922479140667432) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 9150566955237920948296) (lf 16040583343) (lf 16040583343)) (lf 66526963769429) (lf 3195149)) (node (node (lf 10256777031044682629126) (lf 8043600165833586163756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 134701181263908) (lf 855787295844221082) (lf 855787295844221082)) (lf 7181492323) (lf 3440961)) (node (node (lf 1318945) (lf 8412553067204515938358) (lf 1318945) (lf 1318945)) (node (lf 46734143692805) (lf 1103512761730449446) (lf 46734143692805) (lf 46734143692805)) (lf 128108608659657) (lf 3506547)) (node (node (lf 1333122667058085924) (lf 1008908577555529786) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5436465227) (lf 828755801064947750) (lf 5436465227) (lf 5436465227)) (lf 2007251) (lf 1035930175722176523)))) (node (node (node (node (lf 548875) (lf 981901273039798283) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 8486403099391829803072) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 16712130791)) (node (node (lf 1302667) (lf 1008911876090232872) (lf 1302667) (lf 1302667)) (node (lf 417811) (lf 9150566961834990714964) (lf 417811) (lf 417811)) (lf 104576584825608357357895706) (lf 3195163)) (node (node (lf 1777849) (lf 8412580083304722071596) (lf 1777849) (lf 1777849)) (node (lf 12953575611) (lf 1103509461987557396) (lf 12953575611) (lf 12953575611)) (lf 13134568226422340206628) (lf 3375445)) (node (node (lf 123708011454609) (lf 8486457137089800208438) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 1103503967784779846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130857656139946) (lf 94567328481320))) (node (node (node (lf 4630618117) (lf 1035947767908483083) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 8486484164185122619456) (lf 103915460059277) (lf 103915460059277)) (lf 51133264076869) (lf 1007675)) (node (node (lf 11879456909) (lf 1035944469373550632) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 1026943867054456918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690034767) (lf 3260715)) (node (node (lf 12684845197) (lf 8486457131592242069548) (lf 12684845197) (lf 12684845197)) (node (lf 175926222913568) (lf 1103472079396962336) (lf 175926222913568) (lf 175926222913568)) (lf 108203214782563847118798918) (lf 3539291)) (node (node (lf 3020202019) (lf 8486529194683838267446) (lf 3020202019) (lf 3020202019)) (node (lf 128106595147973) (lf 7969759128750899150860) (lf 128106595147973) (lf 128106595147973)) (lf 16040911023) (lf 94563771711499))) (node (node (node (lf 1646725) (lf 1117019160754192486) (lf 1646725) (lf 1646725)) (node (lf 4228243495) (lf 8486457146985404858440) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 3187075)) (node (node (lf 1220629) (lf 1053965465221333032) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9150621008329054142554) (lf 1531963) (lf 1531963)) (lf 53332287299617) (lf 3424567)) (node (node (lf 6375596059) (lf 8634085127377715462188) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 134701180911652) (lf 13356277955) (lf 13356277955)) (lf 66527500755045) (lf 3359083)) (node (node (lf 88858040197222780681601030) (lf 8265042167208377647162) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772377291) (lf 972878685319921696) (lf 15772377291) (lf 15772377291)) (lf 1007735) (lf 1116992772475125814))) (node (node (node (lf 9731940485) (lf 954863182198259752) (lf 9731940485) (lf 9731940485)) (node (lf 35737416605737) (lf 9150593976835685220424) (lf 35737416605737) (lf 35737416605737)) (lf 123709622493385) (lf 3162383)) (node (node (lf 12282224791) (lf 8633895976193365557292) (lf 12282224791) (lf 12282224791)) (node (lf 12953559227) (lf 1103472078054785036) (lf 12953559227) (lf 12953559227)) (lf 15772459235) (lf 3260741)) (node (node (lf 1297089471455674384) (lf 8043645207327418089526) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14295802051) (lf 134702523875376) (lf 14295802051) (lf 14295802051)) (lf 15638241481) (lf 3408249)) (node (node (lf 90067113590792198824411146) (lf 8265123232001670463546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 891813892429758502) (lf 5302214727) (lf 5302214727)) (lf 2023603) (lf 954868679756480523)))) (node (node (node (node (lf 1204357) (lf 1053958868151468043) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8265096213702441074752) (lf 26941055082509) (lf 26941055082509)) (lf 5839151123) (lf 16577781943)) (node (node (lf 1695903) (lf 954873077803057192) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (lf 122610245066907) (lf 3211553)) (node (node (lf 10404368998033136959498) (lf 7822320301741961707564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575599) (lf 134702523662358) (lf 12953575599) (lf 12953575599)) (lf 128108474425541) (lf 3490133)) (node (node (lf 2886000675) (lf 1008906378532274230) (lf 2886000675) (lf 2886000675)) (node (lf 126457260597442) (lf 134705073340496) (lf 126457260597442) (lf 126457260597442)) (lf 7315742765) (lf 116553870016523))) (node (node (node (lf 1155205) (lf 1026943867054456839) (lf 1155205) (lf 1155205)) (node (lf 846773498580123812) (lf 8634085138372831739968) (lf 846773498580123812) (lf 846773498580123812)) (lf 12544200349672429731908) (lf 208915397443676)) (node (node (lf 1204243) (lf 123151745466408) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1035953265466703958) (lf 101717107859607) (lf 101717107859607)) (lf 12913153249393488019486) (lf 3440941)) (node (node (lf 87971266199692) (lf 1008900880974135340) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115557105825) (lf 1103490771094913056) (lf 106115557105825) (lf 106115557105825)) (lf 131407277777095) (lf 3440993)) (node (node (lf 6778331173) (lf 9150620988537844842550) (lf 6778331173) (lf 6778331173)) (node (lf 128107668906181) (lf 828753600833699860) (lf 128107668906181) (lf 128107668906181)) (lf 131407411994831) (lf 1035922479140667403))) (node (node (node (lf 106507) (lf 837764092583575592) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1026930672914841672) (lf 11879702695) (lf 11879702695)) (lf 1777753) (lf 3285391)) (node (node (lf 1220755) (lf 1117018059967332392) (lf 1220755) (lf 1220755)) (node (lf 11585104751532957843482) (lf 9150612004428334268512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15101313240) (lf 3440955)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 101166210834470) (lf 13624729795) (lf 13624729795)) (lf 66527500754985) (lf 3506539)) (node (node (lf 100067236438178) (lf 9150485882748046737466) (lf 100067236438178) (lf 100067236438178)) (node (lf 13624713357) (lf 828759099465662500) (lf 13624713357) (lf 13624713357)) (lf 1007715) (lf 900822189384204346))) (node (node (node (lf 11610988677) (lf 1035927976698888232) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 9150620998433449492552) (lf 106114751783085) (lf 106114751783085)) (lf 16711885013) (lf 3293455)) (node (node (lf 1319063) (lf 7822257251347178405932) (lf 1319063) (lf 1319063)) (node (lf 1581245) (lf 1103490769752735756) (lf 1581245) (lf 1581245)) (lf 15504007363) (lf 3227975)) (node (node (lf 12953329823) (lf 7822320307239519846454) (lf 12953329823) (lf 12953329823)) (node (lf 15369576645) (lf 16443179088) (lf 15369576645) (lf 15369576645)) (lf 1925227) (lf 3506553)) (node (node (lf 102815948431523) (lf 8486511182484352008250) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 999900283486847014) (lf 13893198023) (lf 13893198023)) (lf 1108019663920054450) (lf 1026926274868150283)))) (node (node (node (node (lf 1335435) (lf 119856096297046) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 9150539929242110165056) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14295916691) (lf 206716307161176)) (node (node (lf 2214731789) (lf 1026930672914726952) (lf 2214731789) (lf 2214731789)) (node (lf 20669939748) (lf 8634112170965712289876) (lf 20669939748) (lf 20669939748)) (lf 122060489244826) (lf 3260709)) (node (node (lf 12550627475) (lf 8412616112101741101100) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 1103500666028621846) (lf 12819325103) (lf 12819325103)) (lf 1099004218327990436) (lf 3490135)) (node (node (lf 15235063971) (lf 1116992771199778870) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1103512765085892696) (lf 44535120453701) (lf 44535120453701)) (lf 13503516619794991923246) (lf 123151745089547))) (node (node (node (lf 11074117765) (lf 1035953265466703883) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150611986836148224064) (lf 1433647) (lf 1433647)) (lf 1098997070630109332) (lf 16577847487)) (node (node (lf 1812127763) (lf 136347495612456) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 8412724223781565628506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321375) (lf 3375413)) (node (node (lf 103364831641740) (lf 1116987273641639980) (lf 103364831641740) (lf 103364831641740)) (node (lf 869299194036617376) (lf 1103509462792863776) (lf 869299194036617376) (lf 869299194036617376)) (lf 131407143297191) (lf 3391845)) (node (node (lf 125905692565667) (lf 864793388808405050) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874296258756) (lf 828753601236353050) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040911055) (lf 1116987273641295883))) (node (node (node (lf 1155211) (lf 94563771711528) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 8265123239698251857992) (lf 12819226795) (lf 12819226795)) (lf 53332287348809) (lf 3449251)) (node (node (lf 1745045) (lf 6863008545114027376684) (lf 1745045) (lf 1745045)) (node (lf 105015911276715) (lf 8634112179761805312100) (lf 105015911276715) (lf 105015911276715)) (lf 15101264032) (lf 3326271)) (node (node (lf 12819095707) (lf 7379535399074901999670) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 972868787232243750) (lf 15235375299) (lf 15235375299)) (lf 57731139051561) (lf 3482023)) (node (node (lf 1035927981531652258) (lf 8412670162993851039802) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1654924) (lf 891813892295540772) (lf 1654924) (lf 1654924)) (lf 679987) (lf 1008908577555300359))) (node (node (node (lf 139275) (lf 954865381221548072) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 1026937269984608340) (lf 12953460909) (lf 12953460909)) (lf 16711885001) (lf 3227925)) (node (node (lf 14564139159) (lf 8412553061706957799468) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244511) (lf 1103464382010146836) (lf 35738356244511) (lf 35738356244511)) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 1581217) (lf 8412616117599299239990) (lf 1581217) (lf 1581217)) (node (lf 14295801989) (lf 134706147819630) (lf 14295801989) (lf 14295801989)) (lf 109412288176133265261609002) (lf 3375485)) (node (node (lf 129204361715875) (lf 9150611983537613340730) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 7969786166841337839658) (lf 16040714439) (lf 16040714439)) (lf 2023543) (lf 1116998268757737483))))) (node (node (node (node (node (lf 548869) (lf 116554004594695) (lf 548869) (lf 548869)) (node (lf 8633913991695816810634) (lf 8043681241621995257920) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396644407632502259728) (lf 8560262136579375169606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986798647)) (node (node (lf 1302673) (lf 900825483422728232) (lf 1302673) (lf 1302673)) (node (lf 450611) (lf 8412697198885266473044) (lf 450611) (lf 450611)) (lf 52232909840411) (lf 3277079)) (node (node (lf 1515681) (lf 864785692227010604) (lf 1515681) (lf 1515681)) (node (lf 106115691405495) (lf 1103490770289606676) (lf 106115691405495) (lf 106115691405495)) (lf 57731139018789) (lf 3293521)) (node (node (lf 12953329809) (lf 8043735279319965663286) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 1103509465208782916) (lf 56630687899719) (lf 56630687899719)) (lf 131407411962027) (lf 3506557))) (node (node (node (lf 873787397950750852) (lf 136347495612427) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292621) (lf 1053947873035206720) (lf 97318390292621) (lf 97318390292621)) (lf 51132995625029) (lf 1121531563521802424)) (node (node (lf 5436219409) (lf 981901273039798312) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 1035947767908483158) (lf 30239992635415) (lf 30239992635415)) (lf 6510321749) (lf 3522857)) (node (node (lf 8043618172539877081226) (lf 8043735273822407524396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 134702523695130) (lf 1581121) (lf 1581121)) (lf 57731273252903) (lf 3440987)) (node (node (lf 15235113123) (lf 8412724203990356328502) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 828753600296828940) (lf 57729796874309) (lf 57729796874309)) (lf 16040943791) (lf 837764092583575563))) (node (node (node (lf 188423) (lf 1117018061242564708) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 8043735289215570313288) (lf 3154468903) (lf 3154468903)) (lf 52232775720983) (lf 16510599358)) (node (node (lf 14161207443) (lf 1117012562409111592) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 8634103167064992415834) (lf 16711622839) (lf 16711622839)) (lf 53332690018385) (lf 3522869)) (node (node (lf 6375612447) (lf 9150566939844758159404) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 1103486373316771876) (lf 5570601027) (lf 5570601027)) (lf 9076870068535266164902) (lf 3359079)) (node (node (lf 125355869642884) (lf 7822320309438543102010) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772278987) (lf 972878684917268506) (lf 15772278987) (lf 15772278987)) (lf 1949872) (lf 1035927976698888203))) (node (node (node (lf 9887652990688889487364) (lf 1053936877918584872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 8412724213885960978504) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 3244301)) (node (node (lf 10256777044239291965446) (lf 8264961094718503436332) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844155546) (lf 134704670924888) (lf 855787295844155546) (lf 855787295844155546)) (lf 7181459523) (lf 3522881)) (node (node (lf 53330676293663) (lf 8633913996089433210934) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953868501719538221060) (lf 134702523826218) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16712016103) (lf 3539315)) (node (node (lf 1333122667527872548) (lf 1026922976333447226) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 5436465223) (lf 828759099599880230) (lf 5436465223) (lf 5436465223)) (lf 2007219) (lf 1053944574500093963)))) (node (node (node (node (lf 548883) (lf 1008922874092453972) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 9150485886046581620800) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 16712130743)) (node (node (lf 1433739) (lf 1026926274868150312) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 8412724220483030745172) (lf 3959873587) (lf 3959873587)) (lf 104576584816600607743361050) (lf 3244315)) (node (node (lf 972878685320429716) (lf 8486367059599694495788) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691372719) (lf 1103469879702585366) (lf 106115691372719) (lf 106115691372719)) (lf 13134550210374361710628) (lf 3391829)) (node (node (lf 1335331) (lf 8634031089679745056822) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1103509465343000646) (lf 127007486189767) (lf 127007486189767)) (lf 130857655943338) (lf 100059182333963))) (node (node (node (lf 2483200005) (lf 1053962166686400523) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 9150566950839874437184) (lf 103915728511141) (lf 103915728511141)) (lf 51133264076821) (lf 1007725)) (node (node (lf 1319057) (lf 1053958868151468072) (lf 1319057) (lf 1319057)) (node (lf 11437512780695877238806) (lf 1035951066443415638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332690001999) (lf 3309867)) (node (node (lf 12684894357) (lf 8634031084182186917932) (lf 12684894357) (lf 12684894357)) (node (lf 106115691421873) (lf 1103475377931894816) (lf 106115691421873) (lf 106115691421873)) (lf 108203214782563847118798886) (lf 3277151)) (node (node (lf 6778298403) (lf 8634103147273783115830) (lf 6778298403) (lf 6778298403)) (node (lf 13490512069) (lf 7969786150348663422988) (lf 13490512069) (lf 13490512069)) (lf 1958095) (lf 981879282806915083))) (node (node (node (lf 1646737) (lf 1117021358502264843) (lf 1646737) (lf 1646737)) (node (lf 7449468967) (lf 8634031099575349706824) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 5704425491) (lf 1117015860944044072) (lf 5704425491) (lf 5704425491)) (node (lf 34638576050203) (lf 9150639022727563657306) (lf 34638576050203) (lf 34638576050203)) (lf 12986944728738600517712) (lf 3522871)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103500666968145956) (lf 13624713411) (lf 13624713411)) (lf 57731273498697) (lf 3391851)) (node (node (lf 88859811084653856798556166) (lf 8412616119798322495546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 828753601907441700) (lf 129207314800843) (lf 129207314800843)) (lf 974947) (lf 864793387331960843))) (node (node (node (lf 11611021453) (lf 981884780365135912) (lf 11611021453) (lf 11611021453)) (node (lf 26941055115281) (lf 8486529204579442917448) (lf 26941055115281) (lf 26941055115281)) (lf 15101272277) (lf 3211535)) (node (node (lf 100615985488019) (lf 9150404810258172526636) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 1103473177566429196) (lf 12685107373) (lf 12685107373)) (lf 15369789635) (lf 3342661)) (node (node (lf 1319071) (lf 8265006136212335362102) (lf 1319071) (lf 1319071)) (node (lf 15369543875) (lf 134702926594110) (lf 15369543875) (lf 15369543875)) (lf 136904835899593) (lf 3424633)) (node (node (lf 90068884478223274941366282) (lf 8412697184591615311930) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 909828290939273254) (lf 6375989323) (lf 6375989323)) (lf 1859795) (lf 954868683447631936)))) (node (node (node (node (lf 1335429) (lf 1117009263874179083) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 8412670166292385923136) (lf 59926672416805) (lf 59926672416805)) (lf 102157552558725185994768402) (lf 2039929)) (node (node (lf 1695919) (lf 109956934729768) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 8486529211176512684116) (lf 12550824099) (lf 12550824099)) (lf 122610245001371) (lf 3244321)) (node (node (lf 10671579283) (lf 900814489246040108) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 1103489670912180246) (lf 12953575583) (lf 12953575583)) (lf 128108474179749) (lf 3539285)) (node (node (lf 11208532131) (lf 1026920777310191670) (lf 11208532131) (lf 11208532131)) (node (lf 126457663258823) (lf 134705744511056) (lf 126457663258823) (lf 126457663258823)) (lf 7315693613) (lf 5771689995))) (node (node (node (lf 1220741) (lf 1035951066443415563) (lf 1220741) (lf 1220741)) (node (lf 846773498580123788) (lf 9150593972437638709312) (lf 846773498580123788) (lf 846773498580123788)) (lf 12544200349672429731860) (lf 2007229)) (node (node (lf 1543675923) (lf 125351037157416) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1117018059967332438) (lf 100617327796375) (lf 100617327796375)) (lf 123710025195727) (lf 3457325)) (node (node (lf 103364831690900) (lf 1026915279752052780) (lf 103364831690900) (lf 103364831690900)) (node (lf 869299194305118384) (lf 134700912476192) (lf 869299194305118384) (lf 869299194305118384)) (lf 131407277777063) (lf 3490145)) (node (node (lf 3020201989) (lf 9150639002936354357302) (lf 3020201989) (lf 3020201989)) (node (lf 14564270277) (lf 828753600967917590) (lf 14564270277) (lf 14564270277)) (lf 131407411994799) (lf 1035922481624170540))) (node (node (node (lf 221195) (lf 864785690750451752) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1035937872303800392) (lf 12819243183) (lf 12819243183)) (lf 53332287348821) (lf 3293443)) (node (node (lf 14295408787) (lf 1053968763756265512) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 8634112177562782056544) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 123709958062240) (lf 3473723)) (node (node (lf 12819112095) (lf 8634112148975479734316) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1103490771497566246) (lf 14161600707) (lf 14161600707)) (lf 57731273269289) (lf 3285391)) (node (node (lf 126455515504802) (lf 954865381355978810) (lf 126455515504802) (lf 126455515504802)) (node (lf 1654980) (lf 7305703376888051138596) (lf 1654980) (lf 1654980)) (lf 1007699) (lf 954865381221548043))) (node (node (node (lf 1155205) (lf 1053942375476805672) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 9150639012831959007304) (lf 11879702701) (lf 11879702701)) (lf 136904298930377) (lf 3326223)) (node (node (lf 12416458903) (lf 837764094462738476) (lf 12416458903) (lf 12416458903)) (node (lf 1548461) (lf 1103492968776024076) (lf 1548461) (lf 1548461)) (lf 15504007331) (lf 3260743)) (node (node (lf 15100813471) (lf 900819986804178998) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 134704671424600) (lf 125908377215173) (lf 125908377215173)) (lf 59930565173323) (lf 3539321)) (node (node (lf 129204227498147) (lf 8634085135074296856634) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 1044936279760633894) (lf 14966972619) (lf 14966972619)) (lf 2040053) (lf 1035933474257109003)))) (node (node (node (node (lf 1597579) (lf 123154631229526) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 981890277923536960) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14698569923) (lf 206716307046488)) (node (node (lf 3288473613) (lf 1035937872303685672) (lf 3288473613) (lf 3288473613)) (node (lf 20669939732) (lf 9150621005030519259220) (lf 20669939732) (lf 20669939732)) (lf 122060489179290) (lf 3260711)) (node (node (lf 14698111123) (lf 8486403088396713525292) (lf 14698111123) (lf 14698111123)) (node (lf 12819325087) (lf 1103503964563554326) (lf 12819325087) (lf 12819325087)) (lf 1099005867796758692) (lf 3178841)) (node (node (lf 11476983971) (lf 8265123229802647207990) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 1103509466953613406) (lf 48933166964805) (lf 48933166964805)) (lf 1648378493627121710) (lf 125351036780555))) (node (node (node (lf 13221601413) (lf 1053967664244621319) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 8634112159970596012096) (lf 3288719403) (lf 3288719403)) (lf 9002984002601856041108) (lf 16577716415)) (node (node (lf 10403094675) (lf 1008926169741606952) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8486511200076538052698) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967070927) (lf 3391797)) (node (node (lf 1302559) (lf 8265123224305089069100) (lf 1302559) (lf 1302559)) (node (lf 869298094524989600) (lf 1103473179177041956) (lf 869298094524989600) (lf 869298094524989600)) (lf 9076870068535266394310) (lf 3424613)) (node (node (lf 125905692565637) (lf 8265006138411358617658) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 828755800259641370) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 1116987274916986924))) (node (node (node (lf 1269899) (lf 981879282806915112) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 8412697192288196706376) (lf 16040452267) (lf 16040452267)) (lf 66526963769431) (lf 3547567)) (node (node (lf 14295408773) (lf 7379517379178834346028) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276699) (lf 9150621013826612281444) (lf 105015911276699) (lf 105015911276699)) (lf 1859683) (lf 3350935)) (node (node (lf 14966579355) (lf 7822257256844736544822) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1103503965637296166) (lf 1613893) (lf 1613893)) (lf 66527500509225) (lf 3359091)) (node (node (lf 26940786663461) (lf 8486457139288823463994) (lf 26940786663461) (lf 26940786663461)) (node (lf 13557596300) (lf 7969885242734605287460) (lf 13557596300) (lf 13557596300)) (lf 13651140118577370775602) (lf 1008908577555300363))) (node (node (node (lf 253963) (lf 1008908577555300392) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1035944469373567060) (lf 11879686289) (lf 11879686289)) (lf 1117015867454554312) (lf 3277077)) (node (node (lf 1319061) (lf 8633913990591875072044) (lf 1319061) (lf 1319061)) (node (lf 35738356211759) (lf 1103469879568367636) (lf 35738356211759) (lf 35738356211759)) (lf 1876069) (lf 3178833)) (node (node (lf 1843361) (lf 8486403093894271664182) (lf 1843361) (lf 1843361)) (node (lf 15369543813) (lf 1103500668712976446) (lf 15369543813) (lf 15369543813)) (lf 109412288176133265261412394) (lf 3391869)) (node (node (lf 129205167055019) (lf 9150620990736868098106) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 972885284000301124) (lf 16040845519) (lf 16040845519)) (lf 8121147495) (lf 954873081494143048))))) (node (node (node (node (node (lf 155655) (lf 116554004594699) (lf 155655) (lf 155655)) (node (lf 8633913990596238000266) (lf 8265042170506912530496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1513262256791027728) (lf 7986667575)) (node (node (lf 1433745) (lf 954868679756480552) (lf 1433745) (lf 1433745)) (node (lf 483379) (lf 8486484175180238897236) (lf 483379) (lf 483379)) (lf 104576584825608357357961290) (lf 3326231)) (node (node (lf 1777825) (lf 8043645201829859950636) (lf 1777825) (lf 1777825)) (node (lf 106115691405487) (lf 134700107169812) (lf 106115691405487) (lf 106115691405487)) (lf 59930162274341) (lf 3342673)) (node (node (lf 15100813457) (lf 8265096208204882935862) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 134703462613062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411765419) (lf 3539325))) (node (node (node (lf 1409392645) (lf 136348770959446) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 8265123235300205346880) (lf 103915460059301) (lf 103915460059301)) (lf 51132995624981) (lf 1007723)) (node (node (lf 1187981) (lf 1008922871206674472) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1053962166686400598) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3195179)) (node (node (lf 10805797005) (lf 8265096202707324796972) (lf 10805797005) (lf 10805797005)) (node (lf 175926223028272) (lf 1103500666297057306) (lf 175926223028272) (lf 175926223028272)) (lf 56631493189671) (lf 3473755)) (node (node (lf 8338730055520019054755) (lf 8634085132875273601078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 828755799320117260) (lf 57730333745221) (lf 57730333745221)) (lf 1958119) (lf 864785690750451723))) (node (node (node (lf 319495) (lf 1053968763756265483) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 8265096218100487585864) (lf 4228243499) (lf 4228243499)) (lf 48934106488855) (lf 15973728446)) (node (node (lf 14161240211) (lf 1026943867054456872) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 9150612001129799385178) (lf 16711688377) (lf 16711688377)) (lf 53332690018337) (lf 3359031)) (node (node (lf 2080595991) (lf 8412724198492798189612) (lf 2080595991) (lf 2080595991)) (node (lf 6644342851) (lf 1103489671851704356) (lf 6644342851) (lf 6644342851)) (lf 9076870067985174806694) (lf 3408231)) (node (node (lf 56628540153895) (lf 900822185827434554) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 7969885237237047148570) (lf 14698504387) (lf 14698504387)) (lf 15973810352) (lf 1053942377691824182))) (node (node (node (lf 1206973497100812292) (lf 1116987273641295912) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941189365801) (lf 8486511190180933402696) (lf 26941189365801) (lf 26941189365801)) (lf 66526963769417) (lf 3260685)) (node (node (lf 10671546515) (lf 8412535047308448284716) (lf 10671546515) (lf 10671546515)) (node (lf 846779546229620890) (lf 1103464381473275916) (lf 846779546229620890) (lf 846779546229620890)) (lf 7181459491) (lf 3547567)) (node (node (lf 53330676293649) (lf 9150422830154240180278) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495683) (lf 1103500667370799146) (lf 13490495683) (lf 13490495683)) (lf 15638257865) (lf 3252619)) (node (node (lf 1400875) (lf 1053944574500323386) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 855785095410728998) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 1116994970222805003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937269984591883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 954868679890862144) (lf 26941055131661) (lf 26941055131661)) (lf 6107619411) (lf 2023655)) (node (node (lf 1695883) (lf 1035933474257109032) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 8486511196778003169364) (lf 12550856883) (lf 12550856883)) (lf 104576584825607806998102042) (lf 3277083)) (node (node (lf 1269787) (lf 8633941012189639344172) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1103472078725873686) (lf 106115691372703) (lf 106115691372703)) (lf 13134568224772871192612) (lf 3424597)) (node (node (lf 2617548835) (lf 9150539923744552026166) (lf 2617548835) (lf 2617548835)) (node (lf 113263121064130) (lf 1103512763877933126) (lf 113263121064130) (lf 113263121064130)) (lf 129207784521898) (lf 102258474024971))) (node (node (node (lf 4630683653) (lf 1117012562409111563) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 8412724209487914467392) (lf 97318390243469) (lf 97318390243469)) (lf 48933972254741) (lf 1007709)) (node (node (lf 1450129) (lf 1117009263874179112) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 1053965465221333078) (lf 101717107957927) (lf 101717107957927)) (lf 52232909938767) (lf 3375405)) (node (node (lf 12684894349) (lf 9150539918246993887276) (lf 12684894349) (lf 12684894349)) (node (lf 106115691389105) (lf 134702523744288) (lf 106115691389105) (lf 106115691389105)) (lf 108203214755541699262988326) (lf 3318163)) (node (node (lf 3020234789) (lf 9150611981338590085174) (lf 3020234789) (lf 3020234789)) (node (lf 14564270279) (lf 972878683977744396) (lf 14564270279) (lf 14564270279)) (lf 1958063) (lf 1026915279751708683))) (node (node (node (lf 13422952580) (lf 1117021359777448042) (lf 13422952580) (lf 13422952580)) (node (lf 7449600047) (lf 9150539933640156676168) (lf 7449600047) (lf 7449600047)) (lf 103367511432038939215151126) (lf 3227907)) (node (node (lf 5704425477) (lf 1035953265466703912) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909034) (lf 8486529217773582450784) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12986944728738600517664) (lf 3359035)) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1103509463061299236) (lf 14161584323) (lf 14161584323)) (lf 57731273498665) (lf 3441003)) (node (node (lf 88859811120685952352403462) (lf 8486403096093294919738) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 8560036937906308562980) (lf 129207314768067) (lf 129207314768067)) (lf 974931) (lf 900822184887795719))) (node (node (node (lf 1187981) (lf 1008906378532012072) (lf 1187981) (lf 1187981)) (node (lf 35737416605713) (lf 8634103157169387765832) (lf 35737416605713) (lf 35737416605713)) (lf 136903762026697) (lf 3244303)) (node (node (lf 100066162565266) (lf 7084387488397454164012) (lf 100066162565266) (lf 100066162565266)) (node (lf 1548475) (lf 1103475376589717516) (lf 1548475) (lf 1548475)) (lf 15369789603) (lf 3162439)) (node (node (lf 12953329823) (lf 8412580088802280210486) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182403) (lf 134703329247300) (lf 125908377182403) (lf 125908377182403)) (lf 16712016073) (lf 3449251)) (node (node (lf 102816082665643) (lf 9150566947541339553850) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 101166210482214) (lf 7449731143) (lf 7449731143)) (lf 1859763) (lf 981890277923356683)))) (node (node (node (node (lf 1597573) (lf 1117009265149542484) (lf 1597573) (lf 1597573)) (node (lf 11068262641749675245580) (lf 8486457142587358347328) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14698586323) (lf 1693419988264484952)) (node (node (lf 927837191354318986) (lf 981894675969933352) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12550824083) (lf 8634103163766457532500) (lf 12550824083) (lf 12550824083)) (lf 120410684874907) (lf 3277089)) (node (node (lf 12550660251) (lf 8043681230626878980140) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309471) (lf 1103490770423824406) (lf 105015911309471) (lf 105015911309471)) (lf 1099005867797004484) (lf 3359063)) (node (node (lf 11476967587) (lf 1035927976699150390) (lf 11476967587) (lf 11476967587)) (node (lf 126457663250626) (lf 1103503968992739416) (lf 126457663250626) (lf 126457663250626)) (lf 1957999) (lf 9328836648))) (node (node (node (lf 1351813) (lf 1117015860944044043) (lf 1351813) (lf 1351813)) (node (lf 846771849111306380) (lf 8486529200181396406336) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311307415701) (lf 1999036)) (node (node (lf 1812111379) (lf 126450683002920) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1117019159478976598) (lf 105015642742935) (lf 105015642742935)) (lf 15101321435) (lf 3522861)) (node (node (lf 103364831690892) (lf 1035922479141011500) (lf 103364831690892) (lf 103364831690892)) (node (lf 869299194305118368) (lf 1103500666699710496) (lf 869299194305118368) (lf 869299194305118368)) (lf 128108608413863) (lf 3514795)) (node (node (lf 6778363941) (lf 7379562422871689527354) (lf 6778363941) (lf 6778363941)) (node (lf 15638012101) (lf 972878684648833046) (lf 15638012101) (lf 15638012101)) (lf 16040943823) (lf 1053936877918584843))) (node (node (node (lf 352267) (lf 900814488306286632) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1053952271081717832) (lf 16040468655) (lf 16040468655)) (lf 48934106603593) (lf 3318163)) (node (node (lf 14295408787) (lf 1117019159478976552) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559979) (lf 9150621011627589025888) (lf 105016045559979) (lf 105016045559979)) (lf 15101313184) (lf 3506491)) (node (node (lf 14966595743) (lf 9150620983040286703660) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 891803993939427366) (lf 15235342531) (lf 15235342531)) (lf 66527500738633) (lf 3309935)) (node (node (lf 126456052375714) (lf 8043735281518988918842) (lf 126456052375714) (lf 126456052375714)) (node (lf 13557596300) (lf 7969786163542802956324) (lf 13557596300) (lf 13557596300)) (lf 1007667) (lf 102260353220619))) (node (node (node (lf 11610988677) (lf 1116992771199516712) (lf 11610988677) (lf 11610988677)) (node (lf 12953460911) (lf 981901273039814740) (lf 12953460911) (lf 12953460911)) (lf 15101272265) (lf 3178773)) (node (node (lf 1515671) (lf 8043618180232095678508) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 134699570298892) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3293511)) (node (node (lf 123708011454623) (lf 8043681236124437119030) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 134705074077790) (lf 125907571875973) (lf 125907571875973)) (lf 61030076604459) (lf 3187075)) (node (node (lf 129205167038635) (lf 9150593969139103825978) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 1071957877524906022) (lf 16040714443) (lf 16040714443)) (lf 2007269) (lf 1035933476740448320)))) (node (node (node (node (lf 1335443) (lf 125351037157387) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 1008911876090413120) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14698569875) (lf 136904835801273)) (node (node (lf 5435957261) (lf 1053952271081603112) (lf 5435957261) (lf 5435957261)) (node (lf 169328146415636) (lf 9150639019429028773972) (lf 169328146415636) (lf 169328146415636)) (lf 120410617757850) (lf 3309863)) (node (node (lf 14698373275) (lf 8633977040986658373676) (lf 14698373275) (lf 14698373275)) (node (lf 12819292335) (lf 1103509462121775126) (lf 12819292335) (lf 12819292335)) (lf 1892455) (lf 3342681)) (node (node (lf 12013854883) (lf 8412697182392592056374) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 6272586616372495335436) (lf 48933703852103) (lf 48933703852103)) (lf 16040943847) (lf 125353654517800))) (node (node (node (lf 11074183301) (lf 1053967664244621323) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 9150620994035402981440) (lf 3288719399) (lf 3288719399)) (lf 1098995421161226388) (lf 16040845503)) (node (node (lf 12013707411) (lf 1026940568519524392) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8634085152666482901082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967070879) (lf 3424565)) (node (node (lf 2214846491) (lf 8412697176895033917484) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 747687706351681572) (lf 1597507) (lf 1597507)) (lf 9076870068535266394278) (lf 3457381)) (node (node (lf 94569074278532) (lf 8412580091001303466042) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 7453250302382673575962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040927409) (lf 837769590141796363))) (node (node (node (lf 1400971) (lf 1008900880973791272) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 8486484168583169130568) (lf 12819226791) (lf 12819226791)) (lf 66526426882121) (lf 3383707)) (node (node (lf 14295408773) (lf 7822239236948668891180) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 9150639028225121796196) (lf 105015911211163) (lf 105015911211163)) (lf 6913040483) (lf 3375425)) (node (node (lf 14966579351) (lf 8043618185729653817398) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 999890384996515878) (lf 46734143692867) (lf 46734143692867)) (lf 15638257893) (lf 3391859)) (node (node (lf 57727112241189) (lf 8634031091878768312378) (lf 57727112241189) (lf 57727112241189)) (node (lf 1605772) (lf 8560181053094384680996) (lf 1605772) (lf 1605772)) (lf 2023669) (lf 1008908580441292858))) (node (node (node (lf 647179) (lf 1026922976333217832) (lf 647179) (lf 647179)) (node (lf 12953460881) (lf 1053958868151484500) (lf 12953460881) (lf 12953460881)) (lf 1794139) (lf 3162391)) (node (node (lf 1515669) (lf 9150422824656682041388) (lf 1515669) (lf 1515669)) (node (lf 35738356211743) (lf 1103472078591655956) (lf 35738356211743) (lf 35738356211743)) (lf 59930162520101) (lf 3211601)) (node (node (lf 12953329809) (lf 8633977046484216512566) (lf 12953329809) (lf 12953329809)) (node (lf 125908377182341) (lf 1103509464806129726) (lf 125908377182341) (lf 125908377182341)) (lf 109412288167125515646877738) (lf 3416479)) (node (node (lf 129205167022243) (lf 9150639005135377612858) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396644407632502259728) (lf 972886383511928902) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147479) (lf 109960491614280))))))
set_option maxRecDepth 524288 in
private def p25597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8238cc76f0e311b2e3b786ca8e7b1dbc39e47378efe1d92358c77f0d61193e3b3864e8cf71d9c33d46e78eee33f2372c6e70dc91b6637386d88d8b1b9c36246b78dce1ada352c6e70d491cd639b87348e531cdc394471b8e6e1c6a389c7370e251d463ad87508e931d6c3a4473f8eb61cfa32cc7890cb11d2e3c4874a8e8b1e243a246dd8dba1d62398c6dd0e611c7e36e871e8e0f1b7438346ed8dba1bb2397c72f0ead10563aa84148e5b1d5439646978eaa1a5a326c7790c9918ce3c386328efb1e1431947658efa18ca3b1c7830c651d763c086328bbb1d942ee47098ec6177232cc75d0bb910563848414801f196400746558caa003a328c651001d193e327800e8c9b19340074cb3817601146594cdf827e337a673c62919cd319602f8c6498bb017c62e4c5f80be317a113c05f044d14662fb85188413017c104420180be0802101c05f0405081602f8204983f017c60f420780be081a310c5f50c4110ee2fc843a8a3b17dc28e451b8bee146a220c5f9088110f62fc843c887317e421c443f8bf210fa311c5f50c4518962fa862498f3182c63c4c4386a6310a61bc037186d337e02a80b702211ad627b80248d4f1b04341c75b0d6919b61788232829305241668cdf02d10b360a48047054e0b32040c6a90d4e1d9c3bc86830cda038c25780809a47168432346898eee1a22690c0b501c1347e2828aaa9a3b132c1ff4d1b832a070a610c05f1841346601b804e9a2f00cc68ac567009d344e07b82be9a2311dc26d4d0f8762013a686c4c9080519f63aa867c9a17025c05580b10275342662885469a0f016c03083da8df71de437d4d0580be094404b4d0384fa025a338c0810ce2038a1e8c06107a1340612980968cd7094c2e2464b8102192c33546758cea020267fc55f038530ce2648c3299fb19ac040475f8efe1d7c2ee4cfb84f60ce267cc4c9080933de65b868c9963003c0408cb10c991ab639786ac8dd31d9c3744cf58382070c679c19704691be636e86f88def1bdc0404cf1832e06fa677c66d010130ce0408405186619aa676c2570b8133ae66b832a99d302ac1404cb5832a32d2166c0bb01c107ae16681ea99cf128420784a90911339603c823699c7015c0f54ce184d60caa368c77f0da1337e65b869499bb114c26a4cdb8e0e1b743344cd9815608bc1404cd78eda1b8a66ac25303a5334e30c8cd18c661dac3bf877c999f1b04351c75b0d45333639984ce8e471dfc391476d8ede1db2386c77f0e19332e143829c8d9f0c9c32fc65f0d9d3326143829a998f152c60e4cc5850e0b4436787890ed21862661c40d184532fe1438cbe998307b40408cb10d4d073e0c98529039d32fe14d8c8105a132f63c486ce99770a6c35ccc990c31198e3bc866284e31ae41384c238bba18cc611875c98831774620873899731de435346f78cd61ddc330466f8cde0202379c7670de51a7e34f872f0ded194e3298080996f1d9c34146718d061d9c33746538ca619c233fc7770cfd32d612f82b103a51a3e3aa868e8d0b06cc55546538ca61a140704cb3828e0382345c7790d151bbe3bb86ee99631de43364caf810a0a0234ec6850eaa1a72656c6930cf31de433c4c418f121d720e2c05f03891d360308c408ce71dfc3a646578d3e020432b8672838b096c10241c1838200540e2412580ba030c09246b981021ae43bb866a99570d2c1c9477b8ef618ca654c05d0249329e1fc84d2994b169c32146cd8bf20dc421c465d8cba1b32640cc810d9d067e0cf81a10be5318e1798c62994718242398ca18bea0b1c3124c9f85e632762fc8636993701bc1ef4c7b98f61b3a64cc76b0d7b1dfc35e465b8eda196c3718326992f171464ac265064d192e32586fd0801324e3018385089932463068c8f8bea0b143124c798bea31e236fc19b0049197e32f86de991b1b7c363c7890d8d322e1778636991311ec63a4c8785de32162fa86369907117449a4c818f121aea622c29d0d7f18cc62286be98ff0a140e382a88ec31d842ee470f8ede1c3a63ec6090c851c863c4872098f71e243b44c798aca188263bc0b1050131d62fa856f0c4131ce0c184da8e17113438587178f121c5a638c2e305ca0a541014c6f8ede1afa636c33918d709fc634c277012d319e0378181026d31960d2825d0405318e0bf806f026d31862f08c2898bf096c1004c5d84b2080a62dc37907a931661e583d48e671db43b787328a2f17dc28b4c5788ae31562058432844f065c113820098a70c2c1714c5180c20fcc1a983d0989f0bb41734c4d810a02242604c4b87f2057c260400385e218da000c005000600041f2839f088e0e1c07186f518931d543424c478c661cf4622c76f0f01066e0cc819b0be5310e1f9838e98830fd41e84c3f8b82172412b8c3d87fa025a61dc157098130e62fa86090c4930de057804e986b0edc0274c338eee1bf2618c633064e1df43bf86e0985f178c616c2f50c6d30ae2f18c2985e618da613c487184b18cc3908c238f121dea610c25d0409307e0ce8200983b18642858c1b8ed61cee3bf873a983312842444c178aba119c30e4c158c02186a609c41908360092608c5d10535303e315828d05f20b3a0edc19d04b2076a606c4a10c5212a420784869817302c22e845f140d302e5018467143d3026604897508ce264a604c45d08be25e2603c1c703c1) (q (ReplayFast.packedGroup 6 0x65c1004dc582aa36ea6e1cc1b0c313706270850e9b7f36d404b805d05cd36f66688c14890b12141df4dbb84aa0c8a6dcc255050136de39a877c8f0f00bc3c34db580be096c04b4671808a19c267bc147022233dc0714db384f20bc46d8c071046936be1f78521071136b604a808903aa00540274dab82b2030c0774d9987e636626d4c15b05be096c1914da798de1b8a6d2c305051e0b826d1c0790275368626f850a9b3f102c22a84348e8b1d1439c4d9d89be19626cdc60d0ad2188a366c4170d9936661a983909b2f1cf43a74d958bea30b26c9c2850d8a0a6a6c8c7130ef9363e25084ce9b1b105c21d4d698b2235a26c5c417087d36262b585169b0f01e408f81389b0b02c42698157187d360e3b187510afd36063a586ae9aef13746acc3790a35340e3698c6f19952c96275858895eb060c19b48498796126241dc11f093520d61ba8516904713bc01247e38ee6186a3d9c76b0c3515f606f843e85a713bc2768024844f118c219835d07bd086e2be8227106a1f8c41184b909760b4c393868300a2014c02b85c10b8a099441d884704361eca423c2751a0520ee02882d30e4a1db442388490ad231f441d82550b2a025c13e87b2908f15242ff86188fc71f8c2bec5a10afa211a3f1c2d30e561b6432086470bbe0bdc6bb86368afb0b4c39387510e561b6402a805900ae165c2be85810b2616442ec87b310760b542fb87e310570bb431b42d3844e20d457a82d30bd219042d685af0c8a014426b881182aa061c04b42d3844e20d457a805100aa016459288110f8a20ac1698d7d0c8d1f162518d5885a70bdc113883515ea014402a80570936047c3f18d7d0c82177c3e282d29afb16bc2d68d5f9832135a66ec5af012d335e66b8328983306040b88096964b089c41a8af5164711b426947f581b610ea3e2c60910921b443708b23108e189c30887c500aa0bdc31d87650a9218dc2e182f304ca0c9c3fa4b238c12212430885fb0bce089c41a8af50b42348c31b858b05ee0bcc177825b1aee0c8c36981710eda337430d4af580aa016425384b71056208c207848e95d311646b347a18ea21d8a113c7a1044e1f8c17786370bc217dc41d85910b2a211c3d985a1091707dc2c542278f4218c46af805500b2014c02b8227107616442ca88470f66168417a80790c82190c31b8af5094e0bdc1e582d310561b5c394848a844f089c40887a10c62015402c80570bee18dc17a87b3050e164c16a88470dae13ac2d087290b1235641e5882a844f1e846af85f90c6e0bd417787b30b2a164c41d884706f213ac2d0851b0c86162c12d82268f430154029805715d2129440885f90c6e0bd417787b30fc60a1c16a87a10da92ba602a805300ae30644158d7d0fc60bbc31b85e30bf217d42f288111092118c08f8ae909362c8c1718b25164e12fc25e825b0152040e08181349aff18cc2e5861a8f431a0c10e81af0f4135f6315805500ae1dec1438cbd05a935ee6688616983318a46af805500b230946ac848b1022129c2fc86450c6e0bdc60c8d769af307dc1704d7780aa015c17782d30fc535d61858d709ae709ec2e24d718b42190a6b7c28705a935b62378c749ad7065c1014d6980b2015c6ad4d6799a2186a6b2c1630671358e31e82e29abf208c304884908ba18443e285df00ae357c3fa8c150ed61b446078c8b0fc5357e41186091092117430885fb0bbe357a6aecce71aba1c926afc7c51abe1f8c6b0c2eb0c6d357e02a8057051a0b543698d5d8eda186a2bec05900ae165c2d0857c9ab713842bf457d8afa211a6acc40d091902a602d80a9012d355e00981be9aab318c179809700b604da6a9c34b07520e3a6a8c3d1069a0f7a6a7c027008a026c032875b0cfe19826a6c5f7038534be2788588986b0194697816a8d6b02bc34ec03918690d5e27c86b486ab184432042cd86ae0d542f941cb854e0b3434e81ca86670ccc31b4d4b8b5a19026a4c25501620cc41404c8d991a0c9a6a3c5b70c81351627585169a8716842c64d4189421d7269fc257050134f60b0832286130c2404b4d3b82c230f269cc341070d34de2d180969a6b0bd411b4d338a3e0e42698c16b00ce34be33186929a5b0d3c1c04d2b87f20e5a61ec263187934a61fc83949a4f19ec3324d2586960fe41c746898d12044a690c287059d101e383840699fb332464082ce99f30a6c35e86e1064d3316265816a997f31243284c19997a1dea3c4c34b071d1e1e21780d08f0b038c67b81128eef1ddc191478381a21e0633e86508eff0d2c1cb47798cb21aea3bbc2630c811dbe38d870882d302ec09f86650cc2199c65b86890d2e0384088816905460b2c192832286a30d2c1c0434f86a20d3c2f947678d8e1aea34fc69f071102060a780808ecb180466241eb80ae07aa3b0c3e719f1073e02481ce8eb7050469047598c5632fa2c0c6270b0115f6313857c8aff189c2bf457b8c4e15ea2bcc6270af1123e314848e891718a424544878c52121a088c0550221072e02381ca83db015c0f6411380aa044a1c4c049071101960298064878301641e0438780920e1a1c5c0490715073602381cc81c7011407140e5808a0392070c04501c10efe02c83be80cf014c033406980a601a2167c62b059d1236314848c891318a424447578c52306216ac62b05a90b4e31582d285a318ac16847558ede) (ReplayFast.packedGroup 6 0x1c41ef4f6f8bfe3aca7b6c60318453dae0878d6e9ed3118c113861c9ecf007c6544f6581960a727b1c265065533ae675861a9ec3117453d4d5b8b22356a7afc45515693d7630086189eb705b404b4f5982f204da7abc5f718593d561ad83d0844f1dac38682269ea7211c2e24f518c4e138c2fe875f1e813d3e1e8835b069a145a7a6c5971dcd3d2e22c846514ad3d2622c8aae9e8f0dcc2b14f458352146a781c61b0ed61af43868f029e873a1430e4f418ed6186279fc76b0c393a7e39b875d0ed631bc74f86189e7b1584274860b0a793cee35d829a948711742338a429e7315143b54f379e5a352a79acda706553cce18e8f009e6316445174f2f802e070a796c5df0c6d3cae1fb85c4990335bc6408cc89e53047c617849a9e4f1b3c6904f258ad21462791c7550e9e15fa790c36118ad3c7e2b785c89e3b11d42694d9d8c06367278dc04307bd3a7674e8c149e33335c60a4f1786fa06f428d4f1598de0a72789c151012d3c461be83de9e1f11842318a709e1b0d846e04f0b833a09641044f098c121912783c46108c6115452c4f0585920432780cf010c6d3bfe77f84c509962ce26c1c6270b22360a781c4350bb60a726c1c4e11b053346668861c9e03177c3224eff966e13245cb4efd85922dd2759c45d1acd30d604d8c348ecb18ac3b24e518a963942698c09b1a61072e12581ca88a317fc2284c3d80b630f2014c0291d6539262c88e489cc3027c0334dcf84aa373a67bc0bb19ed019601380649b0f0bbc6c341eb848e07aa3b0c0a30ec1073e12481ce9b8316446e04d9f894a367a68bc0a71a2d1d6e022875a9a1f02bc6874c5385d6314a72dc15d1cc131960198e5a8b0b16146324c1f84b2307a77dc11f09393be602a80571add3bde1fe825d012d3bd61fc8d529de717ac1704ef1836e0872777c18309ad3bb60ca81d29dd70a3c15c4ee98622398a773c2f71cc53b962a781b10b2a3682771c25303b13b8600f801303853a260558e888cd70764130866a9dbf06540eb445188b2102c2284edd8c2613a429e4e61818e398261ec0a718793b6e27a8024872314cc1c84c5d833a317224bc0c7092e32a21aac35506453b6627b83c90b113b5e76b8a1308b228d276bc45508ba286a76ac1f704653b4e0bd82f3066d3b4612981d49ca317f426f8e510c313b3e1428c229d9b137c2a586190ed61cec3af862d0a11073629481cc9d97128c20684329a63009c6984ec9825618da763c69902d53b1632d861c9d5f05ac75786989d87050405086709d8306fc28d414f829e112c0714ebf99160c8a748c14f01c11f8e7488ca88e3717fc226871b0fc53af6013809b00cd3aee01380d09d730344346c67b0d19349e013809b1a4d3ade28b8eb58bda10fa759c21300c93ac63b8861c9d5f1c1c2014ead83d2303a755c5ff0c353aa630c8c9905393a9e70b85109d4b18243104ea3823e0a3c1714ea1894637f274fc5d105393a763b586bd1c293a6e32c876880131bd43798c490cde00240714e9989c216442854e9789d2146274ac1a905413a4e26f85088a8b1af415045418a8a179c2a04e91892a0f6a747c49507a604ca746ce510c393a2e1e585889d1308c41404e8780f20f7a6e8c1471ba13a163b58e838d7a0a6a740c1b3199139fe710861c9cfb06dc2ca85109a4f019c69380d09cdf0bbc7374e7b8816324a73cc6090c4539de1638c3899f30a1467c4e758ef20a6a739ce17053539c617a80790471368e17a8da29cdf047c09a4e6d85ee31f2735c4e90a851dbe301876f192539a62f685f1034d399e17682e29ccb0d041ce8386839b09340e6439187f60e42731c6110c8539862498ca89cbf067c0e94e5d86b617ca3c2c14701761e1272dc0a7009d396617a81371caf04ec05e8ca89cab35441ed4e538e961aea6d2c2eb1b4939463b5873b0a11393e2d38e4d8c1e1902725c5fd0c2d39261b08e4789c2142238ac5cf0ba21c52722c61106221912721c3cb07b9158e274856286ef0bd403c823486d30da41bb80249c8316540d8826b043d38fe2368d8c9c7b1d0c35281e09c772f8c5f6857717ed38e63ae8c6f0535158e2b185169c6f18142718c229c6b0bdc652c60f194938ce1798c849c63182c3114db79b6e133a717cc2519cd38b623c86248e131c24715c713086538a62608d229c4f13043234e258b3e170a711c59705ee190a710c76b0d7a332a70fc29d0d8a1dd430d4e1d8b2e190a70dc05b0022017c00d81c3046d38662858e178e7e1b0270ac2850539384e02d805d01b604e2700c2f300b601747004e1198de3322707c2650b8938362d385c29c171afc6644e098bee18da703c76b0d7a3322702c4e10a15380e030805d096e1272700c183026d37fe0f4857a9bfb103421a4dfb80c201746fc4715886a0a7436287149bf3105c24f4df785e6016c02e817b026d37d6178805b0022017c00d80031a9a08da6f9c7510da937c611b8def8022006c0e147a18f4215ea6f6c2ab1bd7378c30c4de98c561cda6f3c06100be350a6ebc62b1bad379630082ab0c36378e32e87749bc305ec19b4ddf80b601740be81369b2336442194ddd8b4217126edc259033a07526ecc2531ba5375e2c981e90ef632f41674dd5834606942f94dd3832a07526e8c0bb0ce1373e0588dcd82aa025a6e5c0b102ae025a6e4c3fb0729088612882211b8f))) (q (ReplayFast.packedGroup 6 0x12944c250d9894a401a86bc0db08e610ea86ac4e10af5434e0d990c8988f189c62350d1836e39f410e90cf8d6e1d0a866c4a509422a12865c4a509422912864cfaf1c2e3812863c6290c4e250a862c1b7218739cc70250c18c52189c56250bf838e14b285ecce70e523ff285dcc7d07fa3c2285cc37120c13d6685c82ef21160b9c171825b063a3d6404b50b9897a0f0c24e50b787ea130285ac3f71cba0f4271cc1b71c7142ce2a68da08a1f385c28750b1821e339a6fcc11f1bf142be7f88902a15b080c173801f004610846ea50ab8a2e010c0df50a988f615b47524ffd8c4e3ff2853c5ff1ab9429604a825d1c4d39b62cb8e6ca1470ef41ae83d49f870ac41704109803e008c21041038212040a638c30b18e1387e30d8e1f0eea032c3728fc3026942862d685c095d317fc574509d85de427284fc4a71c9d3f0608781328eaf10343ab4da59b4a31743088fc0a13b413c08b909c957f18a43138abea13b0c647c88e63213716b426050999afe1b1414d85d70ba2359a84bc1e700c60872544c6290c4e2a22788c0751e2142564d484611301424e14286010551424625284a315813f3e7e78a12a11b09ac1935085958210345494fcf88ce2802783c98708ca25e2513c4a50946289a521cfcf1e0e290c8425089852a0b827e7d08d1f9e4222847c4a11515423653c8a9308be291a845c05d0036080a844ca6b08ae2ac2843cdb107a94216540845b149d420e1fa83f71f7542060aa8134a0ff0b8c172805f052941f602e805f05c941ee1fe8c3aa0f30bbc14a80251f8b046c10140f58632184483682e101ea3f1214ac295052e009283bc05d00b604e2638c2e505c6017c2f58c709f2b3e54832507586160cda839c6290c4e2b326bfc7751afd31c61858c7105ca41c612e8642a0df17fc3008992a0db0a3c18c8611204e0afa835c095098141a617085850be5419e0688cad02d541961858644a0c7189c81f506181b611c4220505f82fe0ce27b2c4090bb63d9282ec5ff08be359a7e0c3051f81416e0d7829aa0b3150c29f83fb071d415e2fb8c8a9d6718047594f659eca10fa0cdc19b037d4156087848ca07311cc81c505383662192828c1630269413e147831905c54136147831905c1412e0d78fae9ff318a47fc5049894a128454450479ca22552822cda5060a3f12821cfaf1369410622687190e4940fe2ff8d669e2b3c542e585d71c3d40f660e876b0bb23a0a81dc5d11ce53ce679c861ca073036c22050379c2e368281ac45d08ce295a819c1b7128140c60db81b310bd323e3068473191d40be4a28fb1134540b60db8d92a0572b1c2508ad2a05306dc0d98866a04f3174170502580ea3dca101c2e705c6096c1015023934a12844cf4d618bf23582810c1b710b9407e2fc8c8aa03b119c529501b81b610fa80cc5ef05c1405e60d8616a02b032c70a4f159ace1d742e88f14a02713a42af85169fcb138c7f2501188be2aaa807c1af118d3f4e7e98dc09fdf16447f7500d88ba29fa805c26b1861402654689271dca229a4c2c9850942261a803c9250942249a802c40f12453fd62e082650a92196e32d86189f430a3c1744dc38b22370c7234f7184ca3f0a79bc40f150139262ca87369c570d847248e2b0e813cce2058aa89de717dc6b04855836e06cc42a4db19f4e36c47fa8fa107a2008c1a68f370b5e080c1778c8b1de617947998c9b1b7d3cde3208f018bbe322a6d8cfa700c20bb44158f371e023ccc2ef831b1ee236c27fac2eb0616191c77983f70b5e3fd41e84f819f02185a623cc471c8d400e0be84d6a003128c2528abe9fff11841b084329ffb164c3be4ffb8bfa359a7fcc40d1b213fde142875f0f653fd601182029fe7118c4d24ff1836e3e227f7c59312153fb62ef85e10a793fae7398da09fd306bc4544fe5870a154422f8fe49fcf1824644498b931e237c4c4898b0a96164c27081b70bfa30727f2c61b0ee21d242954fe3836e3f8626f8cc78bfa331a7efc2850c0a19627eecdcf0b893ee67dc85c29047147428c837d10453f6e17b8c949fb315242e44fd79ec617127b0cf6115193f562cb8fb69fa7385c1504ced99da17227e8c2c51b353f3e22c846514a13f363068fbc9f9706dc7c1cf8318293a161428e850c353f2630d876b0e761af46e0843105413d660378f589f8f25647d5890e9f8b31747754d6598d635927e1c16306553f061608eea9f7f15947dec2c50c453eee30486409f73165c2bc4f938bfa3e4a7dbc2650b8d3ed62b385c09f67118c6b34fb1836e3ebe142829a9cbb0d6472e4fad8ad217027d5c2eb19093ea622c846315553b0601180171d813e8604a80891f413e9e177811f09363e962f186369b27364c3194fa385d60a3c18282e29f430a047954ec186b60d347604f9b850a3e6a7cfc54b1c953c0e76b8a1e8e2b1c547814f9d8a9217027cdc1a905353e66274855f0a313e5e0d98da09f2b17ac6294f938a9618627c8c3191f1f18443224f5f9ebe2b4a779cef30c893e362c887369f1710342058aa29f13189c7c3c4e10b223e16623850a9f070a147424db1908e36c404b4f818ed61c8c6064f7f99960a7414289629efb15742a888ce9ef7326430e4733899e1ccc30b457d86f615f27bcc46708be2aba7bbc2f91e313dd62fc882a9ee70dec1ef4f7185da07bc6a5864507a20b6c18e834d1b7e) (q (ReplayFast.packedGroup 6 0x10841a7835907ae369618d907105c10f5e1eb812700de135c6cfc4b9012d3576555845f217229924cec4a31339330e4d08fcb12853116635833c984b032c6224abfa076142a557c4f31db522961b883d490830dac21f483d8c5240fc6de88e08eaf028c32547559246142a327c92511c624c42058db68c0f1294452457586ba139e7398dc089cb06dc14290ee819b407c06644ad8b2243e2216c45d214d0d1e2ff860113210bfe84383d5094e0ef4243426f8b2a16444ac41ab8bca322a066c42d20ae03344a3826f151a2b442c986271eb22aec2518ae91555033606682ef18e2045c02e830b1916177c32180cf8b5a43d2066c26f085a415c17f84a508c603344a88f59127e103406781ab213a239a0d5c627182a36dc3b584e30aea1c8c4a7909f090d033e4a8862715d224d2066c26f20ae10b417f82ef095a3d6486084e5107a20fc56280cd086226b2066c40d08c6129438a80cd019e180460a82851b7a36dc3b587750d7a1c3439186e51f5e3b2c10a81ab068e0cac1938e1f0c9e059c0b282fd021e19bc255875689cb430423184a50b26139418c8611209e413408781e715d2359c2e685cf0c0e2a8a272c4a50b26118c6de9099035e21c2256c4a51472189c2c98ae914410bfe17f8f5921990bfe4948a970b26189c1778ffd0e520bfc54284ad1312413c0878ce714f512b654b86271252164c3ae8c6f1fd23eba17fc2ef023e413c53d8eb3131109be2168c8720ae0bbc569895315322b7c25286270b2609bc638810f023e2b1c6128ce7156909be82b8c8712a62b7c2c9862715a61294177877d0e5209bc56382ff209e42c455a42ff92a62b7c252826f158e103417f86270b2626bc1428e37194a2b7217fca3b0b26189c557426f8c4e12942c987370dc21df439a87130eba28ec421884105de047c8278ab5135e11542058d9f0eaa032c06780cd09ca139c09a864f02c60ca4267832b05fa0bfc256826f0cdd2abe17b8c3104d6234a303cffd0ef61ca43a584890c0e15ea553c463094a426439b8ff90a0a3cfa550c0a5080129de2ca8997836e426249cc5a70b81248e39f8eb08c93381430e4607894e165c32445018a961564464442d8c0e0bbc2168c71023e140455f8da5064a248c8378939155e264c550859109c20a142518cc2927310b46d28501064a0bbc638811f0c0e248c55f8459081624e44d3899d0b22128c5744939957e36dc270894b200216546de4923957e321c56c8ab1210a42444d4892309c243aa303c2ef085a31c408f8501157e36946438a911526249c53c8a83130e1384837840f21e114062168da505de31c408f830b0a021294303846314ee265c49c8999154e16543148dbc932f189c2c884e11aba10346db88e11fe2152c65289969b6f18047fb4d5d9b7a264253bc463094a0bbc638811f021e17fc6ae8a770b2a364e2c8894294ef418c4a189a1036e0a1414d86c51afd181e28084a5085a36941778c71023e043c1928c8720e6248c303893b205a266a303c4a50816181a491c5950b223f1a303d0730c0e13847178acc8c0f1d743be87550e52339c4d14501885a36941778c71023e043c18590fb0a022a2487d89230bfe117430390491acd248e491898321c629da303c4e10bfe117430381b71ace43e4250854b194a2a1a303c92511be103c67387550e4914061778c71023e2a2464390dd150110c61778606885b140464382ef1b2610c43038ecf0c4e16442168db69d9f252c55789a7036e11647c1442d8c5e41bc270842b036e24cc472845908163fda215cfc9085610b47e94db78eba2ba463789331f62264a218cc8705de2b644a68ab1036e10c44d48607a09e047c84e4431881613842c88627050a181c2188ece9b272a445498a13124e29e487d84e1036e17fc60e85490a962a3c65285a705ee0c644c38fb719f114066c98c870a0218b42ca85911eb2256449c909d08c617fc20588eb0c360a143b586bd0ebe13fc7d745019b26129428084631eb242640db90c71b7a2ba484e88e08a03364c2528c871eb241cc3ae8c6f0e7a140422a8ab9127606dc6e0842f054114062528c8720e60bbc3ae8c6f213a40bc6db8ff909c214048214db7894a41cc3ae8c6f0efa1c4c817840d086a032c6db8faf0eaa06dc49d4db7a0e6266c85e84a9021e41446db4e858b4e3ed26c9cc871dae3ee487d8f59213a364c250900721b629dc0db860108ba3a127accc8b0bca3d6287dc5950b2224b26c9cd93036e24b449188df0c4e3aca6c9d09908ba29fc4c186271b253d6608f8f589f730bbc540892f153e165431384e1036e437482790fb131e0994142860721923ebc2a486c10d761d4432c8409081e2a2c24f83bd1f714376087811f21ba2a2a87dd04f131e33e47d782f70d820b9434181e704313b5e50d8a0f1206286476b85ff036e165487c854b142e329418c8e8512d143e630b8e059836381285ec9b511da266c85e89a2a1ef182c2b28622a1eb16bc63590f3a0be025a813c28f204e3baa878c1b71ceb0a1473a443189c2189c20586590e721aec6e08431053d3f16177801f1f8943be30387791f5d43b678490bb098143ae3aa875ca1d3181c1428778a1cf01d409d50e584d6229a871c4a1205940860d990208eab0a143038754a1c3043c09a50df836e09ac10c4fbf8c163efa237c46f0c4143762508e2ea1b7) (ReplayFast.packedGroup 6 0x1cd40b384d1014a0caa884c0b50826113a1f7c11f05de0b8a0e6c3ef031e0732883c3bd0b1144163689100a20720ac0665101850e0b4287fc28d055143f61ba8d88a1f318ac878c2870cb143be35e862b050e3d9432c50eb851a0be415450e984f617226bcc2ed1af13ad675a851aa1c70dd42b150d58a763f22855c07907b90d6e2c8835a9dab164486a4e478b22391a61ec161187902761768ed48053027401440658136019271bc60d058a38b234fc6271c6d194e0228652810301140404009808a00220e6c5290d3e0732851c1411e65374602a8dd08dbf00dc36f4f359e6a332a139c27904e6025a7eec30b067209e463844f389e60e3a4b8c6090c82098c78445bd8c1e16f432147c7870a2ffa3d9c7c713323f7426b84db096e11b423c89a1131a26d420785ff12e21eca7eec7c719d7114c26d49718f8e1c3439184d7094e12dc4d084a310eb3b2c8518486902312ec26b47c790ea1f1c4b886410c8a352c131881092e312e443a87c712e23f743214971896e12e425d85af0152139243ac609136a06244b885fb02c621d48558ceb04ca17143e381751363061c66e4875831225c42f485df0bf6183c4d88609136a30b4475899902c6438c3ba86e519c221d2871c61b1f26114c22f89ad08720dd44bf50dd88da10ea66bccd70c3133762d68cdca1b70f0c24c50cf8972352a863c335217b095c6e550b1862a0c4c04b50ad896e135a83ac2eb20e942ae4c684591331429e01e80410265427e2c58c1f0a8d427602d806107b9425e02e8061093d4256276836f0a2d1b7604281790db93fe62518ff89f6f0bcc0c1813a92f325e47db508b8b5608d2816c613182640b2843c4ef037614622d5c59f0b560822842c025023641fa83cc237047209d41044dff89c637fa838c5a504a2171210cc1e90431330e661845908ca280a729c1e91ffa394c2bd4e2f835e38ba106c20d064d3f060b18fc0a0db0dbc20c843e9ecf0de48094bfb8b3e162a5e8ccc9175b08346904bab835e21f25d1cf6704011b7665481368427018436e421182c20b8a107c20f17f62eb41088bd6841f083c10682131755083e5d1820f17a141a648184a512110236041808d050133e608e8cf8a0870254821425184a2095c2c5422189d63e642cf82210b15418e0f482ce9fa713ac28c8fd320a3010c28b4e258abe3892657c091195d410e04482809d833b041e84e618056398281fc197040d06662f78199215540ee0ad8ca8a00b07a46404d57803e355a36ec34d00491b6e36d89cb08ca276236dc4632009167645381c7151d0c0e181859d0dba1b6a799c0b501c53c1e13d823892f33c1c233897881f703ec15f415384be075208ac115026a054c0644e2fa11a369c6644b2589d62c942c781971fed26061e383d4893738bc7998a8a8233046424d497992e625e42318980a05f184c816cfcf0be5409e0d781e0a00b119c4e24ffd835e33227fbc58f0b4a08027f8c91908c6244a7e9c4eb0b1e33c428c4fcf85223f3a230c921129a11844974fcf852600927e4c26103a93f1e09d813902db05b46544fc5850e3d0a7dcc07907b53ede84a898e941b3edc5068a1b08c228d27dbcfcf08ca118c50340c185320d3a05fc0bf018217ca7adc47b0c413d660bc8f5a9e970a1c14289609d4f23340e38ad69c0b306404b806d1cb133e620f849a86130be467c4307860e0c2253fc0f508a63b6c06644e589ca0f6a526cf4b149a117c53f4cc39402117c5074a899d4e0a6a2bfc1e70afd262e08f849e8aff0ef42bf483d836e255a07ad01f01e9193e26984db097230621adc4e10af103d60d580f4868f05f417fc4a709ad03d61ad8f591c0a03d417f8cc30c52128c2068a7711d63e0c6db84ff1b790bfe7028f590b220d1c251883d081a128c2c882fe868f1384313864f14ee06dc1a3842a81eb38141ad80f5125a3f2c4c640f59eb22a24702835b09c2262c07a89249c0b0334177906d0c220c64813817d1c09262e1ad84e121f618540db8f830eaa262c77dc54912713ac618c8ca481eb3ac46db88df0c2203d2739c6130a7d387e206840b14390d6e0d5835a9b83433c10f44e587ea354225ac47919410f5e177908b019a047c6338097078612d477d435b9ce60d6c31783d7094638bc78084e487af3c047ac8a8b1552102c56684e101ea0f5a1adcf59019a3f14177908b0bea18248568dc105de17d43048e1f06360d6c2f94f3f85de0c7408b82e29e6f0c6c2d7864289cb2a044978a9f01ea1384272898e81eb0334177906d063203d48138e0581f6136a1ebc9a321d240ba1adc1170bea3d64177908b019a0d6c1eb8f3709f600541c08e049e6f11d476dc17d09b53b5e25c86469d67129c6becd7d0c8139ce78080cd1ce6321c1378eb3125e3fe41b089211d9f05f46884eb38c5209bc3bd87210ec61a0c71780cd036e3acc0878489091a129c1de84d7024e0f6a759c0cd05de0b8c1738c67063a079c6da821d0972018c32083f707b53ac620690049ce73d6406682ef190e09bc8398acd151625145548ffd0ec618cc0db840b0e261a0c3628435205e05f4065904d212e04ea17fcffd0e523fe41ae82fe87af033408b82ef09ea41e403a8e73097230647aa813b00820f5a739c64109ae16ec60c4e2f881a3cda1adc34f06b60f5a70fd0690c8538161eb908307a1370608b82ef0bd2)))) (q (q (ReplayFast.packedGroup 6 0x9d400f81d5039609f455b8b8f0b8200642ef85e516c60afc15e8d3b01fe2e2c2928b1116b22c040c7800e97172c5c5c48b051716003a5c7c5f505922dc42928b50956f170401085228397170401081cb0a470fec1cb41cb8bee3b840e5852302162d0a291c5f71dc2072c5a480190bea17e46c28b4d225a2d8c58784470a45072e13e8019156e36140e54ab78026013c2fb83b5021603e40808cdb16de2ddc5898b710a0a112c55941cb84ea007c0ea827d0bea17e45b18ab71712072c5aa4b6381e203cc6d14ab7a31e17d42fc8523031e2c4458d81cb83be22ac464846311ad063e2e080190896111c5cb8b59187e34ec0ae818f03be2df40e58b268a472adc2ac88b68a4314842918525171d14865b1852116a9463e2fb85f50bf2233c89681df16b1463622c8a5299b700642f285e3187e057c0ae80c88803336c20040eb81d60afa6eccddb1bb208da8c5c5f505922de28c4c60b2247167c89146718ce200240068386a30f3b8c12c8bfaa30b23940db89a4a30721544465181815e39d601c804e903b180473a47b580be16442ca87b917f61ed2404c80908b2118c40e48099012117440651298bda17a4894517f8816116421a517d80c2017c02e82e90be2127a63dcc1518f6303a8abc46b09b545261bc909c9a6b016c02f8d34a1a7018402d837307b141fe12386529c23164c10c8e110d653e8602f805d06323e82818c06100be163a21bc4370701405e02f805d201f0bac1724eff88f63a9275dc02300420a62741c2f31c1139961bc8eb499d716448694cbfa02e391a60dc631170f15648ab4b8185ea3bfa58ac025024641fa402c36b078e0f720ddc4ef037635623cbcc1b0a1911a61e28588801f1e5c2fb8b15001e2de440283b7085e11a45a183df00f207025a5c73b1d0617642864b3582aa1912007c105001d2c5658a8b318bea17e45214b2d96e20f942004b2b953206cc4574b1582fa003a575c6010d723eba402cb6f076e2de238fd031201e251a342c685116519e62ec829a801f1e5c007842f0cf21c7c5bc80f7163e20145ca471f8f2e003c21786790e3e0edc5b78b8101ee2c54402d0a3028232dc34a8cc48e3f032c31a871d98ca04ea33cc4530bea17e459d8b31076e136c521400f801e11a62fb85f9114606cc53d400f99d61e5c007871d168603dc58780b521461a0434386790e3e11a46328ebb15d511a61cc846909962d2a38ec797100a0e6438e8b7901ee2c7c85186870e3e11a42658b948e3b20142fb80370386065c0c681c122f61c72402c5f7006e070c0cb81c10c6a319461b82348e3b0e641db880501ee2dbc5b98b7109960f942348e650dde1c72402c5f9100a201c53c84cb17022e1c58c802f068202d465f9148801f17dc2fa85f9165e2cec59580f7038200dc5868b350386011405a818d032e2cb402b917b1666290c1db8b31005e445c1a0800ea2f718d41d88d0f18ca08d2879c5f70bf22a340d988a69f47047c7d14f339ae6033277fc27321e536ae2ca915c988331042844c4b8cc63af2263c4531dfe131c59a4b938bc6312c6d583f3093d131e26384cb172505360a68f32988f1644623435180720d428bcc0cb0c6a41da8bbd0bd0b811e5e2a484530bea45dc8bc88bb0f2e118c6c288b2a2f315242fb85f510422ad42a78939156d20862a484530bee118c2ac8aab104236162e48d8509b545de2fa85f922ee2a02685c6351a1545de2fb85f914f615644515175830e136a1cec02f073945ce31f85c4a2e3178c047909709812e2e2238445171545be30982bea2db0a1c0f482d4a17f181485f516b8b4217028b4cabf1dc6170a667cccf204d05460ab81511f29431e18590bb1e1231f417590c720e9459e0368238a2cb18ac61851638bf230b28b0c1b11d310d661ac849107a102fe05f80249ef7032c66584531ef5457e17b82cea2bb06dc2e64c4f83e6313a8adc25f0562397a8acc5651271455e0d985cca2ab0de421c51538b4e157c2e050bd87fa42f28a8c3fd07ea34ba108c15d0421453e30785b10a7d43fe0e390fea24344841888e630676061466e5067816a0504833485391f606cc429470b98aa102c3854bfb89e22fea8a6c59f1a5d452e31a8134a293111c85146758286028c33a514784ba08228a2c605038e43aa367cc0f05f21b3a8a1d0b10c8945060d981af11cd44fe01b819aa27b02ec07141138176044a89dc2f3026d44e66ea8200a26f375462f5135865a18da168c28d05a144ce23684da973f015c02a8b9e8183008c01080c08ddb1bb43345131806e145c0e14cc581463312077cee101dd44be27485610a3109660ce825903a544b65678a9508c62b721f9c3f306a60e5a68ec39f1a390fc61f883e9099944ae0228047055940f61e5849e957f09840ec45cda07a173455f503da07a18626c7c4a91b1d44a62d3853ca24f0f8c200512583a206fa891c4f10a7d168e79585a30b1144860b9830f0675447e3628cc8a23b06d46644cfb85e233ea88dc043042544660fe81ef0199003e37c800ea22f0f942238e64a22b0fac1a48386a22702dc09f8112834b081410081a50b110e761a0839d085e0d92885c4eb0b1514c6298910b055944462d085c2a20b4414370510f8b42162a886c4731871442e22486589ac713c424544d18bd617a408f883b05de358a195c2f92201059e3ba86e50ee6) (q (ReplayFast.packedGroup 6 0x26004838686830ebc62142b3873634e2117cdd50411031615a85f3069e03146098420844b0f9c61941df815e025a0e6c14304821b9a0cec3fb0b8106361fa8358827b0eb473a40ef87560e42073c2f500da04ea072d08d1b4e416a059ccdd0b89012e2b885c0800300042fa827b01ca0b24597804b020e0452025c27b0bea03941648001165e03cc589804b1606003c223844516e22ddc0ab80b281cb012c00085df0bca0394082810b01ee2bf459b8b0d039a003c2238445057e2ccc59c8161016503960008b2f01ca041c5ba40e580962c0c0008b2f001e03cc0008b2f0bbe179458982bb088e11140aa8b7116ee02ce1fc850480cb2d345878b4910422bfa025c00101fe03f459740018bea09f413d800105460b24025803501e2013c0808b13073204540a08b730146132c66284070d31012e13d85f500020a8c1648b030416012c57880650cce1a5c0b185f716e602cc58980f9022a136c0738cc5027a03ba059c0650cd21c1c3338697004e026c2fa82c90bf2050461a8cc50986045423e83af07322cb2025c27b0bea000415182c91606058c13e8225045e31940198b651686344402b8191016600b408a80f9075e0ed458981df16e62dc45b78045028202d45b680a307ca0d041238cb08003012c0808001033a012c08580e50c6a0acc12c8cd516262d0c581823716ca063402280b50eb600b463280570d020ebc1da864d16e20d045b742b380020674025810b01ca177c2f2827d0576077c019824d80720f7a0f5c4d708f9077e0858163009e34441d783b5077217045a181df16f207ac5b984c916ed07ae2fb8b1316e22dbc5bb844b1a3d077e69d816122e1067601b818e81cb03e4025c16309b60394000819d01e22dd4598804b031e039a0cec16301ca0004086803500f2063c2ef85e50c6a09f46ec8237026e34540ce82590b820aec16f85aa81cb03fc000827b0bea0b2415981df1612058c07241df81fe17d413d800105920ac415981630416073458d824d16fa050405a875b044a08bc63286810d0e2d9c5a6839919721c1c0c881eb164e2e440518761156e0f845cb41cd81fe09ec2fa82c9056603962fa85f909b6290c025818f039a039400cc3fb0031063e2fb8d1a8033435429d8023072d00062ef85e50bea09ec105800100322d645a882c901fe03dc15f8b011622003c6a78447088a2bb45aa8b5d18ca30f4072c3b10b8100660858b508003000407880f71606058c000827b01e203e426d80f704ea2dd40b1863501662d0c66c813a8003082c00c800101ca042c5898d4f0202042c58140e582162bc2000c18f003209ec10586530002077c0728af3162e353c58240e58146150c38086ff196e198c2d48141088e0392000c0ff15e22c4c5b88b730282132c0008c348ca7177c2f28115049a03fc15e454387ca34720c7c019031e03fc0b183678c6a04ea126caf91636353c58441df95ee2c1c6a78b18831f09f41058af11626353c5818035009e011e1d683de8033011c2f285e1045e08940d3801900b600cc63283ad004a0d4c1ea4047808e17942f0822f044a069c00c827b031e016c0198c65021600941b383ba831f177c2f085430bca0af48c58b8f1686077c4394047845e08940b185bf15ce011c2df822f044a319468b83b90d6a09341cc818e808f011c126c03322f5011e12681630bee17842ef85f50a8e15c468880ff0772073402341cf816a194a023c04716ce2e245c88b1b00ae073c1f280a30282195a573c5bf045e08940198c651a2e45ec1dc86b5073234445cd818f01fe0732126c245049a2da255bc05720fd1a6e33e869a9043111c0074577a24e15dc37f86fb07810f861f0815d0a091a161ae8e868a4b149459e45a995f6019457345058bee18d413e88471a0a016c6f841158bea3bf2073cb43160602ce1c4800e803317dc77080130032007c13e827504f6013c1cc81150b7e343c2b383b90d6a0754073884707c202cc0c780f101e6030c8a540b38bee3b8405985f5059203fc08280f7054634440e68b9117122c6c5cd8b59166e14a412680a30282086c32941cd839a0e24587844716910e262fb85f5071243cc22c8ad3071706cc46643898bee17d42fc845508ba2caa0e6c5f7001e2bfc5838afd09961a12073c5f71dc2177c2f285f50bc6039c0c782c901fe0e2c15f418f8bee2d0c5b78b7b16ea2c4c5b88b510682111c29481cd03662aca08ac27d0026013c13d85f71dc200642f085df0bea17e413a85c1031e16a404b80e7071204542a18ab7075a0ebc1648b4316de2dd45a8850503be22a4469845911690456009804f0b82039c1c485a90032007c2ef85e50c6a178c29d8cd516c6361441082bb01fe045258ec44708862c72410c01f19aa006469d82b11b9e2dd4263882116262dc42258b76904317d42fc8a79116620845584b6381ce177c2f285e30216040415d838b82b603221c4c13d0a3e0e640598b9523162c7c15180e10d0e1be455b853b171a0f941c58389088e0d045cc83b517092ade2ef85e50bc645bc15e815b01fe03220c7c27b04ea09f42e08019003e177c2f281d5031e462c07482bf057a2c7c69d80ff02162e745858b9903971114007418f84ea007c0ea85c10bee3b8401081cb031e2cf429285231691063e0e58275003e075413d85df0bca2adc5c7818f01d2042c15e418f84f6) (ReplayFast.packedGroup 6 0x153446b4bd394de375c48d48358b12163c12e9138845f096c11747679bb63baa29ccbd30c3e2f5a237c3791d6d10f62b6846e8757153c6034391815a041c73a844086df179c41a41eb8c2207aa15dc47108790ab63b382ac832b13bc0ca8518856b0be487f8de31d8507ae06683191ae1070e63283d8831f017478940c78c6a0cf2062c1d308c102fe1a583ad072100d601b81951a36013c04380891ba600d41d587891da100d668d8037009e021c6e98195017e3efc01b8195031e346c05f804f0106021c6e98cff0a7230dc0e185351da20dbc30980c5037e428c632836d1f9e009401a902f018e07ac65a82b483d70aec086863f03d50ad673382b486df0dbc81642b5a2de422a062c2b52262031267fc0371a36013c0438dd3032a02fc76e80371a36013c0438dd3032a33fa5d0c05300b22e828cdc2ed05c1465e609843e9a37346c8cb81951da206542e34d1b8ad6346a898c5f3083f107c20e80249da300dc0e184e92261171e7688fc90b8d22ce22c846311653b760ca8edd038546661f48404a32f065401b8373038505a60b480689a3700dc68d4ef789b6055c26942458cae0fdc24541ed832609140f641f589f207d42c540c9883e032202fc05f1ded465627b84f92189464e2b7916aa323381c30b518f8a9617f465f518b86160bac17041d388ca118c48c40bf83a6013a01ac035017d46260d78882a2f706dc705517781a604ca85ec643217a191286ac86f10ee118c43543698ad643548438368a2eb07dc8854b058b2a09ac0d88b04a2e317ac2f7853e84df09bc4a9859315bd40de0d98e810a9e40da8b7cf990abe08b42e45151a2a213028aac4771b09453e1e58d2ea27b0b342a35127a2aa17b46ac4785821e1e12882c45b081e12a43b750f388e21d6a710c5a10c81305e7108c16a1c318047544d4586e63512851c0ad1a313b0e2fe85530c311e16882832889570be41468c151e3237943b58775028a02d485186d10dca32dc60782d1064e1a5402b823d0f0a028476184ab02d543660aa8776a1ab145c16981bd0a39434614381b3216d4326546859115213cc67988a32848f092c1238be2845f17ac2f285f1045d431606a80dd0049002605180088a87028c2a14fff894a3ffa82fc2f320bd08662c9821895430fa45504a7f89fa29fa07ac4fd01e941fe048907e872717841c942b387ca0aca861c56523112e7e278914e8cdb09ec336415980a62e7a092c159024942161779084a16f16448614aa78c522a9a766c5fd1d9942962c990c4a1231644864508f8b2a4342778c5951de141fe18990a49e0f0bc47834fdd89864362638c2eb18e13df62ab8f7c95e312545784fb3828e44f277ec17306753a6e1438e9a81cf0b7c042808720762e8c05e80e69d7f12543a643938bce17bc1c94e5181be035c5574e0586e60f526fec25f03b137ce24383bd07a9124e2f885e920ca124c6294df185d63f726f0c60521fd376616390c69b9b169c7744ccd999a3aaa6e0c197228d36b625e8d4a9b4f182c79e8e6b1d2e09847764d898d06087a59cc2f3167135ee0e881a6891310346fe8489019643826b1c4df217d353e26b8175030e337432086470b8a177c30882551d7d351e18f8e629a6f137c2a6852a9a5b01c42724bf98aaa071c5fc4ae785e22b9a68fce5106ba3e4c3b590ef0ed134762c88595121d0d6625f83589a2f025c25e85b706b1345625e8d469a1f0dcc6c44cdba2ee1722660c057198110de020843699b318342b28ca50b4e39e4158853e866b0cd43224cd58c02334a65dc30b066a419265cc605055132c635081e2995b06cc33c4c598c560a343af46ed80560d9437680668cf31d8c319873f0d8a19e261ac595036e1cec35e86798cf2142a2d5c5ab0bda40f2619c4a51f652e6e5c38878971f11747554b8d98d614125bdc3570b1d2dde0a0816a8bbb137c30185dc95130a1c5444b698a6a2afa5b2c3730a392d8e2a585fd19750cd619b8335217a190a57bc3f515ed0b36166838e96bb097c69e4b55803e008c4118380807b0f2c7458c5907b617bc01e8d2c96730b046f04b338b423ba2598c60f0c891dde3bb8644965b33146568786890b0fb42424b27807e00ec09c45098eba174c2844b198af637cc1674393859a0e4a100c0230402081c12e8ed8962f183c304857096230f2c6a14b0d88c635ea583c2df1cb52c166e0850a960305846524afd83ee0bb411b4afb83660a1c65d4af98b3e358a2d2c5a51a6d2bd61bd843e954b167c7da481b954a17fc30089910bf6190c1888a1d15ea0c6418f82f70c8212ec25c881b0ba20394702893095ef0d341e84aa58bfe17f42d38aa495eb17fc4584af385d60cda578c15d216d2bb61798af495cf09ec19a4ab7a19e21ce8ba80969043085c353829a8eb70dc4220443d86ea10f42f68d888cf719ec06846bf8d7e412a338c17b19f5195e0fb858e8ca7009427c81ff0b570f2c2c745a9a122423c54943dd80ea0dec1ee426384c6373229dcc29050114de6148cd88a0b0bcc19c44b3878a34ba0e9c08703a50fee26484b287c311742318a0e833f0e64621400b833e0752004c3e502820e7c2238009001619c2004c39f00110eae1d885371b5a0e52004c141088e00221cbc4eb0a3503be1a580ee872302241c742e99cce317417443598c82179c2c44225828a08921a7c3e307fd))) (q (q (ReplayFast.packedGroup 6 0x21d2574c0cf1ff6334477d8a6c903730b42ef80011ce20ddc0cb8733041308248a3825b0c851cce61680011bb910ae17a8079215604e41de9054831f059c067873313622ba4572818f14c6245c40d8a61036e10ac705418f831e2bd62298eda831f2b9406784a3081a36441ae83d5077a0d1c0c74ae9819e2974538891b14de128c2c98ae914a52b962ca8591123d26c62d08ed90b8217144d884b9071e15c458b8a4d89e2427a4d8c5a109ae348c32086111b891f3e683845309a63bdc26d84b9108e26c42e242d7985a01e47dc80011e5637746a8416793a627340b388f10b2a272425182d7132d059e4e484a3081a1ccc4e58aa70b22274461680790002059c7b4473380f205f480184bb1cb119760db90cb1c15194e0678e0a8ba70be47174583a19e3d4a284c281079f02ac09b43cd8ab2152c44e42d788b2271a0b2c40b1b39048e81e812310920f2c16f8b7b0b1a34ec03583da81c307dc80c8656819f0b5c06780e102ca17d488140cf819e12dc76e816485af03840b286090bea033c14ec5a10799059614e862705ae29d45268583019e12dc253862705ae29d407083cf019614240b24583819e3e9c070450982c639ba237c5a11d150b6627885b11d150b5e16b829d14860b5c14e847d01c2168457280cf05b2179c1e6c3cd1ae10b662d08e8b019d0b5e06782d7096e17b42f384990b060fc216bc0cf01c212dc2d08647221e0fc416b8f2c853b033c20b8dfb01c20b64237829d207a048c329429d819e105c14e884088df033c14e841715e90dfe4cb891885bb13ac88742d9853a033c20b90dd1b1a11cc070862714ea295c5348b8f05ba13446fd841705b211ba16ec62714de29d4067829d1b1a114c2fc80e10c5e18b44158997123d0b663b5873b0eda10fc1ae85f901c218bc313862d0a921424537906d06fe144c14a85f2853b033c20b80e101960b6430484730c4210e41ae82dd0a9218bc31385d70c5a0a743608c6f0e7e14242b48a6e85bb182420b8dfb0bf246541e585f305ba127a1e7c62f0c4e18b478a8a7485b3033c16c84b716450b6664e80cf1bf6032c2e99195082e03841e7849f05b2163a1e7c0e1019e37ec06585d3232a0f3a16ec2dd1ae10f3e1e790c503fe443a2e9c62f0c4e18b453a8a6914ae117478a44cf896e134a1f8c4b70c810f361e5858d05ae18da17ec3cd1a2d033e0678f0101c1076618d85b90c85033e31481d914c6033c502862714c203842eb85cb0b4235c48ac889705ee0c6452f8977038e171415482651919076631480cf140a189c53085cb0b4235c417b8ff50b89033e07086270c520c2c06781d9096e29846b880cf03b212dc314862714c212e425d80e10616405c17585eb231607f404b818b18d9076631481d90c4e298406780e105fa17ac2f3863918a60c0e578858885fb18a40ec862714c235d407041d981c20c2c0ec85a105fa35c20ecc1d9019e12fc25e84a701c20c2c80b82eb0c5e189c2e58a69060629d481a8d650e650c0e7d580e083b3038418590171bb2152406784bf097a038418590170c4e076453a8c6b222107662a480cf097e12f425380e10616405c1758c6b0672058c88881658c5e189c5348a57206a3332067c0e1061605940708f95024203841858647202e0bac06741658c4e18a46918a6081c318ac31489c901c2272c0b281632159038631580e1136e189c4e8862913921f4c0ec89d3099e183c4e783030aa621e2181c62b0fa618a44e4862713a203844db81d913a6271c22e84cf0c1e273c599895b02ca18bc2eb85cb0ba6185c3b887690ee61d24363873510f2071c85f82a9049e0fc40a18302899f1684266cd150999076631580e1136e189c4e88b3312b61684304916b22b231f42678879139e0c4c0e381d916b6187c5a944cf88a632820b2c6290c56272407089b70c4e27440b289d30c1234543e985a1099b35c4227d0b1089b09fc2e241658c56189c4e88629139216840b282fd8bce3a2a0b2c62b0c4e274407089b70c5227244e385a10fa635c46d68641062a31ac0b281678a9244420b2c6290c56272431785cb094e12dc4e5845d0e65038631580e113a6175c0b286bd0536059c0d7887882cf18ac2fa8c270c6d059631580e113a6189c4e886e10b4231f417b8c9681c30384315862713a218a44e4862f0baa172c316842302ca1b6c84c861b03521dac386843306ba0e5c4e6899711e201e472141658c56189c4e88629139212dc0b285e91c410596315862713a218a442489c881c318a431589c90c5e18b44e2841701c23c5422987f481c318a431589c9138a1f3c3e8862f0baa172c31680cb1c7e36344e389cb08a62e3c6bf90990ed21dcc372865d005a1c5c39a8eeb094e1334267844d089e44240b3816507ca034433b867f0dce038417e8327047e424a775c6290c56272420b86271092274276ec47909a5309e17782f511e12cc63078b310c820bdc2cb82cf0bb215ea11bc5b11c99063e3148c2682db01e411b8e7104ea09f46d18139031e3ee41e283f5078605b46d8907882db007c0f9816c9ce707447394ed1850a032c7544eb783523e0a751c1891a21378e1778ea2841b0be41068c0e9a370bd41194cff850a438234fc5930d3d32ee2b78e78996b0bac185907d1975301e858833497af2f5c6038add0ab629ca603c5550a9e29c25ebc8a111a6) (ReplayFast.packedGroup 6 0x299e532803d18da32345cd8ca1170e299c49c854922ba215a533ca67123a29540db8e07171d328626f85fd1a3d323608a803c98e7341c6a78b7b89722dea532cc6d12362734143803d022a29945298b8f0ed61af482d889a98db458c01e4c3b8aa629b25e9c1e91da92d9e66e8d47012d26c64d88ae4866b184416083348e971ce43a58ed48feb105c3fa4aed82c241ac19146478c8e05541aa4ae982fe05bc61d805f023e403a52ecd8d0876106c7e34a4b913621e444f82872149274668390b092fb12ec32249738c8a41ec3214913995244ea43ac1a90d6d200e1e58df88ffb3ebc70a81a90f9f032c35b477b86ba3d946db45dd819e25f42ee8974857b3f3c15e46b79b463dc4738464f85ea33922d1ca6708ba2952269c5ed0be244f2244c1b71241045e0ad9080822b11b476d403d822a00f418590171bb200f408b811486b309fc1ac41178616329408b827704f603342b8916a84ef0c2c80b850520be09dc0b784d119ba190a13bc30b202e141482f816f19ba0b5c71385e70b463cca08bc30b202e0bac0c18aed067209fc13b864f0206045c1accc6b19ba3b5a16bc30b0912419208ac359022a292416b8a43149e114c3fe87cf09a6136c4898cdb0a9236aa16bc359022a2924527803d05ae322c2f28f3f0cba25cc7e58f83122606a40008e7085af00f408a8a490ffa0b5a08ac11506b317d4645803c822b0d6401e847d1486322c2f28f3f022a197630883191f22378c244d09b0c850d6601e83590c123cdc23c8d071dee2ada1acc359007a0bbc6ef82d789120bbc31b82d70bca177c2f08a7f1e7e3cdc8678d71221e025c16f8c66891312dc2688d7c86b329c4401803d05de0d640be8a5308b21c5475580cb0ed639bc31b870d0e4629742ef8eb309110d662518b1914b9059e28580c5a23e1d0a01ec167007a292c0b38e3302ce03146ca803d06b2197435b877b15ca129443a80cf13a121d657280cf123e24548ac84e108160a1c7b6891c8ef703140b38d9516211ade8ac8a510816309a32ecd95019e2824532891b094a197453785930c661adc44d826b035e086232ec6090bea18dc6b882f505ee226c14380e512350d6625b8e0314ee19720b3c03d02ce031443a82f30c6e133440d84cf007a290c23e835916ce1dec53a8ae912411dee252877a96cf29a448c8ae983d206dc5b3903f16990d660678a7114ca29bc48d84a50b260a1c6de8bd312f60bdc59c42fd8b42379c1e582fd16220d647a94875818a00f4067881b16322c4443a8ae515d229ac4e8892095d3033c521877b094a29445348ae9081617fc2708e9a8ef72b94067875d0ef61db45748c6d09c231cc4cb891498e7033c20585ff21e131b60678f6f14ad2ba67558a5090eb29c45328875123629bc252859315d12c462d083cb16223a2c0d285e718a7096c6b84b19896e380c6a745479886151a266c2f30b42379c31b85df09990bf604a808901260bf253bc6111af92746252917a8fa707a458c4653864e079c13283768b9f36442e78d6687e30b1c73c403d87e227348ac89cf0ca627341f880c522b2273c26f85f50c1227143e989cb094a29dc2c889d10b4200f253bc0cf0ec61cfc28581b310f11f4e3048dad0fa612dc4b88d5e8ca7153c43c43f1938a273406280cf13a60fc426789cb0db61294329895b16660c444e88ca50b22273c2a585fd1619194e7e58c52899f12dc77743f193a6271432983f113961b6c252881b14ee23c21f8c6111b5a12dc26783f109ae19141ae85af064202a41ef465393a62714067895b0ca6272c36d84a5182a1dac7248c53903623c2329c7d3096e353a267c4b707e2133c72785a108a6273c8c789d0818b03147198652896b182425a4ba38366137c1428fdf1e75194e0628653138a292e5249159149617d4616891316a6224a5bdcd070976211c2e285a11a5a337232ec6091e12436426b4653818a17d40678c2d09fe2dec5d18653122e296c2ca865c984f0a1c0678a671132309c52846538ca60a1c20680cf22b2247442b8915184f3a0436285dc974718240678a5d1412246c251889b035e38bc70582f70b2635c45374b7b819e27344e488f122b2128c2ca89cf0eba1cf4772887896a73a0446ece171dc913fe23c8eda818b031440d84ff138a29244898b23148e432c2ca80cf22f513fe06284ff14861df62298c728dbb01bc36e44ff818a206c27f8a5d14c6245c7e58b5b12ed13fe062881b16a613fc53889210ca706dc2ca84a30ca513fe20680cf16f61df42ca8ae5166623746db84ff1f051df6251840d019e1df43ae8ff90e521db41ae8f9f1b7a37cc2538e4f1c8a25f2591cd0716452dee17986370bbe3184401891b16462dec2c98a6f0b42443c6b886410b1241fc18a83f5012e2e8c6314b7b8946033c6de897b16b70c4459c4b53939a274c478859517352c8e17986370bbe433c0c18eef097631ac8b98b8c954f169c2e2437f84f637720c7c5a70ae1031606289c502cf2924527881b12260a1c0db8dab16c6152449c8a4a818b206c0c780c514ba298c48b8a5b0b2a06dc8658463213103160b3881b031e033c251837f018a21d42ca917a90eb3c3c532437f96460dfc2ca8921123221d448a45038a0e140c7a1437f8946033c1bf917b12410dfe2518aa706fd2c8e5388a6514a621d6251840d1d5612a43b5870d0e46)) (q (ReplayFast.packedGroup 6 0x1946328888d2096242a328c8551d31120e2529184890326e40f48902884b164460a87690c4e180414284251acd09267d88248882b28547d88902849300c46b484e10c4e18041428e15035a36dc89583450172195432886ad082a1204241835b1ab60cac1248ce29a3f164468f4d2d931236ac46f42a5881618041524d1f895a138465f8d1d83522f5e1ae857e9743028c83342a589c63d441c2852f054a114218bc2c122410ba618b82e882db0bd40b64b7b896e2dea1e6c3cd17ad2d560529198856b17f415a401b80362d521fdc3e707f50dd62b583748adb13d473940e185da03821b7c56d06dd29ae2768a6a908301545d0422f85b608ba20cc4191081345e2528f68844f129411347a18c4e1e822bbc3e30aed345617990f495f7156457d4b0d894a2c32689c5611b4d2d5600a8b54839b02840e643fb828a0fea58ad17d162911863158e0a83a7074c2304ced8b2a437a672d07d2111333639d8dab09c2391c47088db06ba17fc877457f8c9e15fc855477b85f223f232cc61d0ed61af439d862709c21dec72341d39fe2074c2338926884b13846e184250cb132a64c484a5134932364a384a51251275e8008c8c933b275c25089d8930b2614252899c994743345464c8da0922a4218ec31d063636fa641c1831f6e02f489d442b86ba10aa639c98d11be45b44ae4c6d894a231a4c1c6c5209511664c18459130d260e231845d1305314664189468d9b11c4366437586ea147261dc5f10bd6397c8b84aed95da206c5768fd90002322a619c6010bfa26aa613ccc91f5e258a5cdc9ed095227924c9c4632019116622c8992824304845cd849d0be208425cdc121093d2e06000863695db2e045764b8f945e129450a4aed8a9242845764b8182f60bcc68385490b92428431b827f18d6177c603914302ba03fc8a54af39f523d82576cd070a9217246768caf03bd22e64d384a5131922d645a88e70b2223aa45ac5930b2a26b2459cd1d1fde28e21c6c38d0981216e87d89290b262a5a366c371114a1b3445945cf916a231a2bac28d0ae909de13d82768867173c2ea84328b9f173c62a885b0b2622e2232c45f08ca29ea572c1e918f52b6e048906a94fb103c38d4a71863e18444bd846d156d29be315862711f929b67ee9007094624f2535c36d0a2d00fe01d803f027527367ac813a8a6f13a4735834b20b111de23b853706e629ac4e6453788ee14dc4e64a6b8a9230dc2e44537863e17dc29b49cd88ee152428c89cd01d2341c23b91530a9213bc2e385ef0c220afc19085c90b8202bc66e45378a92172429b83de863f0c7c2d78e62916731441dd48ab91921294455443b916610ea534c4eb1a1d29961ba906087c30f8450f84591425148e29185c0833317bc0cc49cd9a0e1524411c51d06da208a0ccc1990a3125f627790c492f71844190897c91ab12842528a86919f165c73148638a9245aa280c46314f911de23b8efb079a341c18c86111f22398c6b88f3707fa0ba42a044778a023bec1e68477139914067ce8efb079a16842808a6510c6154c56d8efb0aa6233c2c9881b129d233e30a90b9103644b454a894f035e129484c48639f3a21fc2d088d11df6233c2fe83cd10c6164c40d886090c718ac85c8c33115114067ce8efb0a02152c2ac85a111aa16441e690b9103629a4455897b10c529a62a585590a02118c4554a679bb6374c11949198c562462532c8c70aa62b3a44dc16f066d0f367be83cd1efa30ec44d41a5834a1632528d03514d1292e2fc84170be5292642385c8941717e481648a38b3e17022a0c04d012d0ae668982b88877228c22e88a688730c7c04b437b86f610ec21c836b21890dee20c8c13218a0dec220453f8bda394421d44f38a8214fc1fc84f293d7128c25289ea9413000465749cf8b9202ac27249cd9a0e15246c249b798ee136a4d8ce4507fa3ba24cbc62b1c9125ee252899692b711dc439cef710e5247e1828af2923b0c646f140c9823a032248dc3fd17010cd61888334916b117445a49198c4e27e2365c30f012d1a968c68a488bbb0bd42dac079026d151e37286b68913060c28243ab8b6616d404b43038a8e34ba01ec03d0912328c18142079baa081a174c28f02be057417482be860700f480f8489007a323c01e84890606105c86b430398da0c0c64683ab019e26c42ee86a514062814505891911091a966368303091232343528ae5136200f41d585dd05f211cc7528549123a1b2c48d897b04d612848b246a58c1216846b88aed1f750eae06789b71396256c43c88f1139216540d8826b094218cc61886a505ee0eac65289ce9237434448f46cb9496215a181cc6d007a122450489cd1236226c181826b05f20c9c36786e303ce07a43658a6f228a2fec53647d385f21f4a4d8ce4f15da32924bdca51081e309a2eec86912ee25d41438e81081e1b142ee491d912e43445304919881e2e8a181cc8f12f50b8e2d08d711a4617ac2f3830305c51fd60d88fe08aeb07a47914503850a2d8a244c489193e00f2244c7f50a0629c401e8c8d091216548b18920891329ac8b1848901b6274c14380cf1c1612845318417162210fc2ba8a748a07140c3fad01f0079140e01e8a6514ce16543fa916315ca23c448c8b11050e245c48a89b108ba103c48e85031d9926c67278b0122a11fd65328a67007a26c423687f518e5) (ReplayFast.packedGroup 6 0x10cc318803115da18743b58769019a12dc2328ca91a5a1384241875488cb12b423244b78c6211fc2509023230a1922256c4230da21af466688e712c63dfc8b6911d03d202dc69082fb81a20bec2bf4465999a25ba124c4330c6200c45768615049210dc6548b8721a910de85c8c08849312b421b861d0eea1b943b586bd0c62036c23286b7049206a48118d87184d12b630e876b0ce61cec3188b65195111962ff80db0d6e265422cc1a90b9910de30e876b0ce61cec3188b6512dd10ce21984370062189c57684590c3a33443b587690e1a3d5c2c980310866116421b88df11c2102c62a85ff06ba033480988db11d2138c87c4437886600c43138aed0c2a10dc1138591195a435221bc4330062189c576861d0ed61dd435e87370dca164445a896f134a262468b87150bb6032c43a829a88670aac21941bd837a3ad2219c0310c4e2bb42198437134a16448378cd2886f117423384370b22265221bc627007a43cc0658e9e886700c43138aed19a2458c45a42279fe62622018c433044e00c42328aed0c0210da232c031050a2bb430086190ed61af4113890f20b6224221bc6190ed61da43ba86bd0da21b1c37290570ef510ce2198227006210dc57686010c321dac35e8a7f19c510de3008aed0c321dac35e86d10ed21b1c3ba86e50ef510ce0188a390062089c487842b95da36aa113c60115da089c30c876b0eea1af437287fc885339941bc81bb037b06f48cb422785ea00c45128227084f05f47048ecf00f20f7c6d184db1f720d3421b4227806218045768a3308ba185c03c84271432102c113442788ba036c75b816c884b3a8476580cb0855104e0d48aea849318643b586730e7613846e18d1d1d3108be69a884722ce025a07acca3219a128c55d40b98bd6451c1178642806302e4018860101ea2bb430c87750dca104c22984db1a0e058c0ba824888272bac0d48453224e18543568a428823119c22f8aac817302e4767817d0603135c25b81bf98ca13920c8cd0f0d5a13bc7888f57037d02e6018819109fa180407a8aed0c321dd4372876b0d7a18541428aeb1c2a1ff40d480cd1f321ab423e8301059210446558bff017212942138f511192412c4a440b9817227544ee83851389104657581a90c0218643b586bd1c2a13f4313851b08220e4c05c89d513ba1f1c4e24301806203d45768aeb03523e6430086190ed21b1c3b586bd1c2a064427e87710e921c3431386151ace164c164830108220d742198c550caa24da208c51b17fa13742148db6860302e447942ab86f229940eecc6507bd06e62078fde83232bb401886010c321dac35e8e15019623c457540b995d6180430c876b0d7a385401682850ed21b1c3688ae505f20cac63d81dd055602ec0c881b90d360342018caed060200c405c8af3035b3b3c0d64249830e33747eb41ad88ca1a92018c1ad0c0203d457686190ed61af470a80cb00621dd437287fd0ca23b3c0be82ef0e3906b607a81ad0c022bb430c87750dca1dac35e87fd019a19420d6c0f515da00c630084ad197e00c430c876b0ce635a427085910ed21b1c36886bd0c4e0a1470a81ad1ace36dc212912b0492104420987828603180457686190ed61af48b186590b9e405487983008b9f180457686190ed61af405c8c512096173a32cc6150592180457686190ed61af432c846d180640542368441076e0c0232cd16301ea2bb406686590ca3180430c87690d8e1dac35e8aeb0ca22b9417c81dd10c11946429904b10fd1206240901d1555120622f803c882b1d242974391995e023482181de860311b41c884da854b189c7c64179939e30fa07acaed01ea05e4152811502fa3b3c57686011986185c3b586bd0c4e454c70482f5050a135c25b8e1f0ebe138c447904b12190a963008ecf0bee04547048cc319160bd44dc8903232206bc443417995da03d47678179022a330a0bcc60102f20a9430b876b0e761af432842a582fa368a0bcc6011da103d63c083e10c4e180457686170ed61af407a84150602284c0bc89090b26180482588f482f3287c3008617140e1da438b87710e920a9451884e91e2e1e1c6d18179009d0c0620a80f50bee2bb4300878107c2189c1808b0d0b26120461689048903164c30086170ed21c5c3b887490816345c4809153054a2432180c3e115da180430b876b0f0e1b4435e8a0f0c4e3ebc70a81a9005a05b40668481120626e46908d6f0b260c0405b8f6f01a212842bfc6890ced105607a878107c23adc35640f58f021054576860107c2185c3b586730e76284c50f8a2f1e62102c2708e471d3231641ae81a9137a15fc07a44158f020f843c384149a2f01e468b441595da180430b876b0d7a189c20a8a15161a3ebc7f78c0b835205b220ac6010c2e1dac33986bd0c4e164468f8b0d08291e1e0658e9c8f031e0485c8c0a8f031e0406d8eb71cc91e0657686010c2e1dac35e873b15da458c328434586ba311a05cc6010c321dac35e8e1515d61da43638285225600b430c876b0ce6189c2708d691b8606b43af80b9068a1e043c3477b9f5e2bb469781dd20961dea697c865041a2202671c8d1209625424c0c36d130130560d98fae96cb13843aa8d1d1c8d07763008faf0cb6077484948f591162c3444348f183523992356c56b16c9195627181c7228a14bc478838511e9084e74382131f71))))) (q (q (q (ReplayFast.packedGroup 6 0x214a46fc16f02fe0bcc6308f2d05fa301a069c11b01a604d2328cd070ca1214e25e90da8eab0bcc09d913b01a640ea328c2f320ea18dc19b833d18c230ac12a831510a61d5400f80d30ca20f14685485398c2318c17e8d548293327c1798149000637d479685e508d2206a3f1cdf505e63cb400185e508d2318461780791b4644ec05e87e30eab40ec745863f109111a6179830b1e7e3694832891b0c85063e1bb84691ce105260bd861509fa052418a8d070eaa02cc2e285c9009a063a2ddc4bd0b7639323aac4fd0382052459182f30c2a0cbc31b8b79165e2d0c38f827f05e63cb431b832f13a2352c1fa8b7307aa132c46d8b7482930bcc19283390eaa016c037814890732e1c21d41498c6e3cb4322864307fa095c2df8097127245a459d8b6116fe057c0ae8b95163e2ca405181488eab0bcc591813b2276034c3aa80cd0fc73cb4322815d0fc51d567968d708cdb3b642c581ff0049036606c90e68caf01bc1ed45cb8796262a2c6c58b0b12446441c402380463cba226c44d210911a60cb8208887b32844aa431d8eaa443a17ec5a508d10b861ae850c80ef0bb40fb8afd00ee01c421e805b052a3394170831d0b4a0f142c641239bce168417e8e8b0bda179c0918d708907410c26d88df1b9e179c321444d83fe33920a8c66d02a23c1a1accdf505f6120c6b943319d4600f2122cd07000617942f0824482ef11346ee817706620d62226c4d70b42377440884b9089a31a2183c5971ae507be0f7809681c30f2c32b80e10bda048a122c1f71af209146d98306813b0a3c04e443992f618442d286411cc612e421c45838c2225ec2d08de70b0502766bc8fdb013915fe18c890089ef13c4817425997f6096442944f589ba441a149ce9f0b96175c75441a38a9e358a05cc1a3017103b614980ec852313d4148443d89ee15fa1b7c36f087926de1fe8ae8935b341c6a749a7a0ee27324d0c6292209089605182248aef0d0c2bb4999830a0cea113c22719a1265e0d98aea82a30c2c0f78cfb02a202a42d68d72931b37ac6f0498390a6307c5fd497f85820c14573491f8582247a4bccc4309dd25964c1874292bf05ec28245038366140a49bcebb1cb9127602e80610939244e626805e921f099476249099ef229423b3c61105da0c643b3904c920b102c87c49018b42398a269c01301be3f1a148c2911af5081e3098c5d040a3084103809509a523d60c18c83122523c62b58a4291d70bdc67d48e985d60c2c17148e7a0963264761477989c61de2472c81106b1120e0bb84828317171426d8ef703161692470c1af15d5237e12889b691b70ecc23e48d59bb63f0a42fc25119d103b630880ec90b3217c25288589193252c2c8894685a70b4c0d39130871b169c2b3838c91230c8421c40ed864203b415f4875820a136a429c5a10c1e3a14181c4f1060520e61e280968e971d2c74c482798c6025a3d0c9f713c211544f4453d83d2375c71187a0871b183c72686430a7a05841c648179baa08222dec3130b792026300828d1bd91ff60d88f848f8f3d7c54c47879e922a4225bcab915b2115454f41d783ae12dc0ca478388aa263a0d0c1d704b2068488747818876233445d8455115d1dee2d08d430b12179c3aa45758b2615d23afc38517f108de11b8b9e8eab1c7462985b88a570e14295471595022a741c28a4e8b73168438a8d708b1f163c2c485b91b8d1d16315862713fd1c7661081c50c85046625f81188e2b34f432046a58b4a162a32cc5ff0bfa2aca296c4df0a5908de2d8860f046e2d74321432b8656196460745ab83ce16aa350c28d05f2379234dc4a513e11a264de84a5137119de46a8abd09462a3a32cc1e7021e16aa1b8c37107bd0b86170815b05cd19566e485c0872b329c1ca452b89be14ac3a2850a844f3354113420189ee08042bf46519fee1622324c6290c5627ba2e7c809102e20e422a88268aff0f242c745118a2a15c2010c021070113be2cf8a4c896f09645b4910a895b162c2c6806106ad010602083808907062c66e44659a5237247dd44378ac238c2219c6a103c90bee5bd84d6849325ec3088d07063e2ada0dfc5fd0bfe288a06ec5ff1fc900c601880dd0f6600c406e89a715da26642ff845d0c2e1dac39d81bf0c6222e425080db1342362c1ae8379135a14440d4816d1cfa23aa0dfc0dd006226642ff8aed134e117430b876b0e1a1da40df897f04922634790840b18aa26b41ae85f71916259487c919109ba3d12124c0dd006226642ff8aed134e117430b876b22c623ac0668965132e0aac4d641bf806203740df90b9131906fe2ff803101ba2bb44d3845d0c2e1dac3868c5506ba3a1c47580cd12ca265c0c889ac81bb03740be8d071d9e353c85681be81bb0924018861501ba10dc0c889788377237c25288e481bb0924219803115da18743b586bd01ba3d5c06681bb05f6129423242fb999225720ddc4330062092406e8aed1eae03344c2847f0c3a1dac36886bd0376129447281af10dd06ee46f896912ba31cc0da8287199607a416780b705f5037657680310c3a1dac35e81bb090503568a48e651ab2035406e82d289070de406d80cd1cca362c0d481bd094211966648960837b33244af41bba2920de43b586bd037606f486280cb09da3a546ac4249886618c40188aed0492119421b8ca91a5a120c2e644658492) (q (ReplayFast.packedGroup 6 0x35c41978ddc832f065c4ab8ae1017226cc2c986270eba31bc7418fb115b9065e56b84a5193e2a7205cc30513fa05ec16082f310962ce4187833d061a099413d8c4504fe255c46b83c915c2169440140a99e160c7c05c89b11c8a082438e82bf02be065c67d80a91e0d091614381e922da0b3c08782f70fa508060c182f31c122b741008079048a44ec4fe810f11ae06cc47587588403060c68882f31c122b7441e80cb053e080464e8a9d0c6e29cc020836103822d1a14fc2f31c122b7441e8c9d153a0c142e589b315960a1420684a3053e1b0c389877d08690d66244826503060bcc09d8da300c6255c7048add0b2a20f410f86b318de3ebc6648359123e27f23ffd05714fe2b723e9c48903060bcc09a80cb026e018c132827b11ae255c0d78e0905422b7436085951b111ed65408ea48f2f2e340bf8096860b0c1459c478b83822d3c2b6d02911a606bc4a944f7975a196a156c285038e0ab4825426189d2158430590591dda0254130838f1e7911ae0e381ffa09609ac667415183fe280c0a889751dd2165c188861108d629545998a5709c6225427b8ae7196a245420989c689ef07fc5018151058225d2209c5931ca5054644a841314b2054448a846b11ce2952209c4f714a607fc501856907e105460ff8a030826296444a827b02a2271c2358a5515da257c30282f71319104e0ff8a0309ee294c13d85690b91054627b8a530ada15242b4889514b20544470891482a313dc529856d0ad229642a481ff1406104c0a8456d83fe280c87484f714a607fc501830b08d629543ff8915112a071c82586c10d461724132827f204e154c52c8fad1e1245ac66e815d18e10926229824883ff07fc48a84f71eae294a0ffc1ff14ae15b44e388950d4f09ac1e4456d89ee415c529453f8b261f4a0ffc5a109ee294c88581e708d629547d68a5903fe271c14388951d860ad43b589750da2457c73141ff89ee294c7d68a59221611ac52a917503fe2454513897511ce225227bc4fd007911ae8a9803c879306bc10c86a71ff90cce23585f909b61d6c096c12d0c6d0c0e056869c852302d474842078ad6081c28d86b50b89081e61b85c4840b21548c181af121505b67f48928803b2bb400e81d10c2605b20fac0cd040907460a4803082db00742fc816d082e327c6fd857d0062081c0b68dfb003a327c01884170afa17bc5578e51019105b628f81d10bda13740fa853f1ca2114c21f835d052205b40d487970c390a46229801d05221654746429188a6248c72390530a1907d670982f50f6a07d20e8cd0703a215f406c85f9040f40bc1b5841907be04c431b41d1803a17e427e85f1204a341c06c8c1303a20a444528206852342d46844207a04a341c60985f91f72322c10381c1052107d66d58b870f15007680f80d909e240c42cf914d17f63a2c1e48333003a307c0fa8567060507d62fc857d09ed007627881f500390cce8a683c909e2167c7459031066615b400ec2f5003a282a181c5e906052afe4c98cf08f9711747c043598306135c3e5817705e63cb43e5835900de12e425d90b10c86025c12b848886b3133c1ac818305e604dc0ae88f51c1229fc4d74abd931e12944d4458f8b960f2c855858e956f2bb430c4ab3810e02141914aad8a663722540c569007905560aa81571e110086009802094cb021c042832321d9294612a8c7c949f37f455f8c7c949b34a46e486408d731ae41504a33898219020a9c1531f9231f2518c723090d25f61e58fd28dbf15ac2fb86ad1a1e29ac6ab85ed0bce1b7a2c7c4eb072e0f2c2c742bb8ad643f415d909512f915ee7a6857a8923124426045378abe0cca021c6132026157c7cc853700864492513c6111ae20b7418c8c5e872717fc2fe8aac857b0e4c655851683ab00dc07c82bc82130754084800a86db0db41be8fce944b0bb48274a238366235a508c5a50b811d9e75887668e9745840f487390e9632f42cb8ee71a41281e54f84a515b122f646684a5115d062e2fc818a8667184c5fd8c1f2245062e23591570666062a303c607114e128c45e46078942181a4eaca17094a28c2445c887094a222a432c1b310c927360db81b310b121960db8864861f0bcc187889a8a5706dc295458b86c2162a295c54d0a5525e650d84a514691c46251840b08ae38aa385c0a90469162e1c2860318aa1c2c38884a70e92162c32048df8816180c38440e9851e0c646bc40c981d20322401c3c50349139603784e48b47289c401458b8b2e34da284ca19094a28ca269c97922990eae1d5858a849b3194126804e882310442d140738bca30b200ec07309a50046008801d0702427206cc0d909fa120c03c82f51ce2264c67a4483800230b218ec07905ea33d473841d98bd217b418e40d9829200c427e80d901a613f430a8149006203646838ddd0b4245ac4c18caf2086120c2b88dbb076635c464d85e71a0a1a9206cc14900623774657904301b20bbc6458f2d05c617846a4910f03b236a428440d9962236ec71440d3a00605f408a8ecf1a0e0bbc64580d301b2237c2f285e10cda01bc4e649cf80720e024e6c2110b49264e03a8f1a92370eac25948df87b60f7c09d83c90081200e50884a114250d5e2fc841710060f2c2be903d109204741ab8e8b0c7220d22e5c2ef1f4a172a3c3c9930f0d194646f865082932bb40a44901882e) (ReplayFast.packedGroup 6 0x33743c0847d00de326c1ed820f18ee3a3a187c57b1a410b5608d801b041606bc16a85a306fa1a2466486c50eea0f8430e42d5835e09ac10f86190ba2416c36081e58d46079210fc26b035e18c43b587750d621af4187821e838b006c10589cd0e3e12940b6411b884e046c00d820b06fa07143188e83099a2bb45ad8d070292059465484590c020a340f48f410b7616f4368867316620b5425f810f104d158e56784a51529150600d86310bfa18643b586731bfe006c3188fe308b1109e741811b0036082c1be82f31e5a30ac84b8aed0a820c4421345418236425c0e2801b029205946548c33051a186426684270ed6116417b86d120c5139e00d820b06fa06ea0e2ce83038a38cc195446998da22a222ccad1094a2a5a0e2c01b036e046c1798c850c6e006c105837d037611a42668a07038a07a422c446982360bcc61590971e5a109a22cc1c11681109e6d686430232345220fc1e919f90e2e46584a511590c7656a84a515350b4e4ee84a513e5084e43e84a510f5063e00d820b019a277c25289f482732574252896082370bcc08d8c850b51046e1098e8301e9006e08d8b5b0035046e09c801b0236063c3f180031bea05fc0b785e10b4a3a2a08dc01b02723d5c08d85a9029203d20c7c1390036000c6fa85e30bca177c429811908d209cc0c741658d36276a09cc11b084e006c42c8c1b1d06323208dce330035032609c81e71ed5006e00d80c915da0bd418e811b094a0e2c2d4897905a6263c14f89e10b96047c6c38165153d0b4e00d838b019225e4169831c8717006c064831d15da0e2a109c63104250e2e17a845903a718c42e6411b8036032418e811b01b225e455e81d3157a25e42d4831d15da0bd42e5811f1b0e2b640b2c5b5019642440b18e1503521af473886e11ec5046e00d80c9063a2bb408d816515b216a448e81bb050e0e2c85b4165952616a418e807915da18bc2e58e4303760d7420f873905b22ac405c828702c9107e2d483cb0c623a4c8a680b88237006c064881b063a2bb408d4213970e181a08dc41f03e6322c51280010236084c738445983522e04738441f8c621164327431d9eae2bb45c7832b063a107c2a084e713e115067ab891d01e9139e7ab8af3048b0a1c30e8e7f1e8609143ba441f863a3d5c1958b8f01ea00c465485cb053e27c218ecf5706562e3c07a84a5063a00c465485cb053e276a18ec4a51eae0cac5c780f515da0c747388265083e1874762877505ee1b946f186b713b6032c73f441f95e60caa18ecf57083e120c18e441f9eae03d417a8b27023e206a195ca99094a2b4a169c2d310350c6e66586bb197a0a1c17a864f1ce2079c13282d51e6a043c0b185b485a716a417a811f1b0e378c2da80cb05ee058c19486e10d7a0a840d988bc83a70a7c0ddc9e1094a27da08ec5cb10350326576801b065632342138a6d06fa0c6c14380c906e6158c64d858f213a047420f80311ea2102408c885316cd032600d842720d229b41be831b03a618743b586d10376184400d8a6d06fa109c1958c8d06360a1c0e98f4303523e6408e8e7f019617dc588831f0e3a107c7a88409212e002c4c08f111f9e0324169432b884e18c45c38858837706ec1958030884f24bc252894c86fb172c066435b92d212944b6435990d6129443742139326084a184ce711b820dda00dc5f5003618da0d5c9eb1339006e31882f506b2006c2b2856910b2047481b8c8c80370bd400d8c8d06b218c442c903722b204764a484a51255006e1ad82f514da41a4177897d18420c240d4851d1f321ab4792837d00363f242f690971046047467c81ab07a6336c8bb430986b20bd42e4826506123f440dd441f92961294496435b85ea0d6c7d68c8c86b70bd41ac8a6d05de2c448ac85c1050e18c42a48859139a40dc85b895486b30bbc17a831b91e6129447c430fa0b60a8414583078dca423467081431a4e129469842e38c16188216dc4571cf506ae24f81179cd2107a069c031148226d417c89fe817302e44fe80d320ae2b72069c0b913fa322c05c89fd01a60bbc08b82e3063226cc142831b0b422b5c80f8a9d094a212c2ef85e10c82443c245858907ea2afc16f8957107a3d6457181350b2a309208bc0b913fa06ac79f80d315ae407c54e84a505de212c57080cd0c4e16443b1873f022e177c0008da5016602242a0822f14e606a478641ab817206ac4fe42cf8bde0b8c16d910e822f02e464589fc81a702e44fe82ef022e382406987fe853f0be40cb424583521b943e742018c5618cc36c8461035230c4690826503ce346a0cbc1970196332c35d86bd197a1b843298d20832f01e417a8da30272058c3c240b981720b2c40d40b991ae065c56e883d19921b04341873f12ae165405c8a3f0d4e33b457081e7221e1374431850a832f255c14380b9147e235c353905b15c21aec2d082dd197a079c6908c0f05ee398c4d9411785ea109a05cc0b913fa0c2c08b8cfb04f6212c0b98185016502e6741811706fe2b745708197077a288c08b80b913660a34273835d2155065e56e8ae1022e065c3a7830706b5065e63780b91366305446b4117832e0bcc4ab884b1d062b7414f86c10d761a0c65e824504023edc630806300de3bc41ac81e7022e1a92122c19712ae2b843ff824513f90a7e7418add01723ec44d94197832e212c1798f2d0ca2))) (q (q (ReplayFast.packedGroup 6 0x2e945f884c5024e2f240a280a302d61a643838761073e067c5f5400d97de027c0158bb3004e018c5f8806717d20e8c2178e610dda1994006867a80cf019c056c0050279019e0318bf117de00ac5d9802717d60e7c05f406397de027c0158bb3004e018c0568beb075e310c5f683e300ce19a438384030202041c77a8bc909922fca080c3af18860f62056cbef00562ecc01383e502022fa41cd80ac820300141da8e7481f3110c22581bb17e100ae0158ba5026203e2034c3d3022100ae09c8bef00d200ac5f4812d02022fc4261816309b206ac5f5839f07ca046c0a08b77088e071434841ab875a3492096c09b02fa2f22015c02b013604e2015c11b005601a42618b5100ce199c34b8b77025a2f22034c0fd00d22fa40808bf117de06ac1cc8bc9075a03c45f58bb5088e0f940a081c50dfa150a0e2c6ef0cfe0e1c00680e282230d3c5f6406982022fc45f781ab073204445f980fd1792046c1f384c5088a0fec0518068822304e408d814117de04045f884cb01b6331434a86930de632dc3458663222e39845f58ba507f204a45dd80bb196604440898c3908fe13040b08be71da60be478141ab8202036c5f88c391485063e2b48e78827303f45e4412f979204bc07ccb510c6d02fe1f280ad813e100403340698e5a1c0c20240298e623b1a002c0a7174a2fbc0028be900522fc40568bc9099603e404c8e61080e19a2002c005017e2faa002cbef07ca02b45e480a7174a00a45f880f90a861c0437f86f30cc63af45d98069000a0e1c223811b81e22ed2034c0a702722e92014c02900d22fac0538ba517de02b45e480af17ca03e408d8bf7031e2a8208dc04917de0f9408d80ad179202bc5f2805301f22fbc04c82410286192a0c7c6ff0cc6063a09cc09900cd01a60d580291dea018c1ef402997de2fcc01484c9027100a65f981f517d6029c5d2813900a601245f780f9044a084c5f783e701f202bc5f28241047a2f9c5f181c50e021bfc37986fb0cc600a45f68349222a12141df844b177611fc5da82df024900a604c80870b0e00a45e68d6b041601a2109cbf70426014c0248bef01f2090c112813883eb2fcc5f783e7038a1bfc33181f4842702bc5f241f597de029c5d28e61017e2fa20e2c0f917de02641ff41ab814e2e9209cc0ad179103e65f78089073203e45f883a3073e2fa43c48bea81f32fbc044813901f22fd41d281aa81f304e41cc8aad01f22fda0d5cd5317d103e65f783e902720e6404c8c4317da016408380af014e03e45e48be5174a2ed40c78243008a050437b413997de02645f580af014e02b402483e517ca2e945e48053031e198c09c8bf70486071209cc0af17ca01245f783e5015a2f240538ba500a6063c33081cd17ce06ac09c41c599de05040ddc0f9176906ae0538ba517de02b45e4818f0cd21c1c1f280991a19063e75e8101176504e631f8bf2823718fc5f340f58c123eec69e8642818b2c2c31b401b8272031407a801b0356063c0628139051a046c07a801b05162e3c0f481b71f62429436085490d061d4410c8fd51da906ae17c8e2f0716063c09c80c500363ab43698c6f038a33220c7c18f02720314151811b01ea00c400d856905aa25e20c7c139023603d400d818f0516222c49c83c905b2099427185c30b2e104a0c7c1390036031417c8e2f031d05961468164831f031409c828d01ea006c1c58939115605960f484e30d9e3f5429f41398036082c07a80cd018a0a8c08d80310d1206ac0dd813902ca15a453586091d4a36b423d838f1a260b4c10981c703ea07fa09cc0c5003603d4142818f214a152400d820b01ea03340628fb10d821cfc49c82d31dca084a07ac01b041603d41be8b1081eb031408d801b0b4603d40d582f9027103d617780c50546321c2d480d91c1203d209cce2f0c0d031618380c50036082c4c2837d02722c4445c86a706b10c1e062811b06b50b6608d89d48517046c28441f585a615544e584a51389059e0db8166818b046c00d820b018a218c06681f50b46275c16c81aa83eb218c2a484771f9a046c00d897905aa139a062c1f5018a3f4414542d98d4e181a145c11b003625e42d484e7051602e416c82d5940e1a9c45e428b80360a2c0d788bc851716a42738cc90d7632f436087510b52139c00d820b06fa18c45888a0709c607a418740c5803618c418e828b0b520cac27381b7018a3682145c11b003618c42fa8c8b038a0b5426f8da10e861b14664829b05421a24109828b060e2c1216ac11b0036082c5c780f502ca2c4416a431d803618c41f081b7084e19dc05c85f505a60a1c6648a890d820d74341843b214a0c7221dc6371c86018c09585ab1de10b4e00d820b0cee0df41694427803630d4370820b084e10ec066837d063216c463e85a88877046c00d8689042638d484644278c62006c0db8cc90d821cfc28584dd0d060a1c852811b084e0b645fd85a30c0e079c676442799b2281a1f0c11b0036082c5c780f50ac60df416c816505ab1164353846883eb006c10582d50c0e0df40fa88ab0b4e3ed421d8043042607147e241f58036082c16a860706fa2c446d5811b0bfa18643b586bd0da207d45c78165199215047a684f683eb17f430c876b0da21af400d820b063e0b54303837d162207d430a811b1116341c1098cc9199606a427b80cb0d5a0bdc7c78e63097e) (ReplayFast.packedGroup 6 0x9e013802f1f9a00aa013c8a709fa00bc2fa8027124e01a45098565151e026c86490371056276204dc02b114e06cc017860d004e249c0748d7113b20bdc66486bd0dc232546ee4069804e249c178827b00d100ae4c3809f0b3a009c493809b05e200bc01582c7000a076c7718232813f009c493802f01361594874409b805e456404d8a8d130e229c04f86c901531af460a409f81362a345098987004e249c4538a8f228a2764176854f050a06cc84880ad15220bdc1678d78813702a40d4809f013502b6547859d197102a60178569130e229c8978f250a3a2a3c8b485e71eb6291c655875f14f1027e8ac802e8137284c54788a7005e261c302859d050a3ebc36086bb0e921b1c8a282a913b20bdc63e85970346415c5464069805e05ec163833c8057261c2ce8edf005600be0138927005e3d5c546402f952600bc06c406399f606140b9805d99ba35ca017ca93003611dc02e8a910c4e018c4ec802f004e249c86485f71055018e16580271036249a02ec5a11526018c4ec8067151a01740f38bfb151e17f457d88a680bb0174509806313b2398c6ee82f704ca3c9a033c0271eae249a031c02701d2249a02ec05d13b2009c4bf892680bb009c49382cb04f60bc418889b11c8a184418f8b3319f6055c054870a805f334c2ff8a7880570b1c0024027804e284c105880d005623a42d089d9114e00bc8a98fad151e2a4c2fe8553035e464436f8a42805f009c509802b1666229c4c3820b151a05245499159151e2594804402b9522229c0158a9315da06bc0178287079242dc1328a8d22a62a3c2fe84e32322104c2cb88f10b8500be453802b15da2a443138027142620344ec82eb0616329454784e3005e0cd44c3402f9526009c509830b194a2a3c2fe88a7035e412c2ce82ad103a1b0453c8749089214ba015ca91004e284c1058609035e00ac2a48569151a33ac4c382c3208a1d2c4ec402b804e0fc45094027805e009c4c3802b13b20be4315801b2016229a017c59315221654546802b004e43944c389d90d9e079c16e402b804e261c192802b152600c430088a7005e165454684eb1a1e291c2ae86190ed61af4825402f914e00ac5498027130e2e1c4738a8d22a62a3a015c02b005e164c8b58a908057229c0158027130e006c35f402f914e09ac0138987041615242b48565151a2a3c2ce81b11c7a4022015c5f50c52189c5418a910c120a72013c02b13b2009c2bf8a908057009c548820b0056229c143905b0d821cfc8b591590ad24024547402b804e2a4454984770596082c6d58a8d0a6e2a3c2fe86190ed61af47fe88a6804f009c4ec86270b2600ac453860d00360b147df8d9b0c462a3c546854909c61ff2015c01b15262bb46698319194a17f454740278d4e229a003c8cd146a2b644a686a713ed001600280ad016d00160038bc901e62fac0038bc9176a0014223810717e100165da802717da2fac0029115000e2f240838bef073e2fc2002c02b176602d40138bed06920fac0028b510de21bd437d8c490782053c7d9814d0ae62fcc5dd8be700ba34ec71d8b0705be18f440b4007800e2fbc26480a3004e2fb41f681451d5d0036068868d2225001e0138bed000e0f8c5f7400781862fcc034806317ee00345f380c317e6058c015800500ce001c04d824700be057c086400781862fc45f9802b1766001c0248beb03562fa4217802e813700345f380c317e2050c0138bed00b21b9c3488cc517dd018e04f80c317e6018c034c11117dd018e0318be9001a2f9c12780c317e22fcc0d58beb00922fbc0138bed00b2028c26586750e0e01a2031c0c317e200ac5d9842f00c6001c6938ba501f200be0138bed068600ac5d9802f06ca1bac33e80d080c7009c5f68059001a2f9c0a1824f00562ecc03180f9174a026c6258cee81f30e64632406381862fc40068be700c6019e0518bee80c7009c5f680590286093c1a1802b176610bc017866f0dd20d92006c00d174a030c5f88bef0996028c5f9802b176604440808beb00c62fa4033839c80c7030c5f88bef000a2fcc0068ba500b634ec5fb81110146132c0808beb004e2fb41a4806317ea0edc07c40639b5e1bcc0314101800a016c69d8bf702c2009c5f683f90202025c6da823b04aa2f8c5f28b550e0a15dc3978be90b360d2c1d68d3282232fc41cc83a3073e2fa46928bea8187030c07cc00d01f104060138005187a05846da8e3a81f331945d240c3876a02de1ea8027813e02dc5f58341004d02de01580c3179204445dd813f00aa03e40808bef016e2fa403080051d0e04d4177811b0476025c0b08be7049e091c5fb85871841046e1cd83e500921d5a088cb511d9103e65f780c31792028c07c410197de030c5e480a307ea03e65f980f9028a13240b540f9804e03e41a08bea81f302dc5f486950de62fcc07c82b28187041c01340bf87360f940a7844b0d0e1be469c40b787a6027e0068ba4804f00345d283d317d204bc0158bb317e2009c5dd80b7027e2cb45f74033816e3ae466f402797de2fc40068ba507a62fa40158bb3085e00bc0138bb5024e2f242658ba0804f00345d2802717e6049c5e4812b092a049406183f507a62fa40ae800500c2025c5f78bf10066027c75f81fd089a34ec256409f874600ac5d9842f005e0cfc1a9836517d6019e37480638e02150a013cbef001a)) (q (ReplayFast.packedGroup 6 0x9414a8c4e851313a41c6426188c62a1a127c16f0a0909265818636837318a40dc424799ba31f2121cdcf2179090669d8338830f061c899423d83a21df411ac031049207460a181d115e61854521845306e63d1c687856b077613b429141d182861e1c2c888388287050c11e8234828708d406581d115da2424149859108a6120489391530352050c208423d993a04c41b8423588a607445768241047a43cc4848235188e0d74220424188ce11748798150847b114c1bc844084771844176904f063241347c8815d1226190a0e8caf503a108d6808803c83a3114c00d823d01b611041ae823b121218c45768379046a00f40e88e470b9a36ac22f8b5b0e8606a44998547143d08f685c801a8477119c22e90b902a108d61bc8d5c845f434c36f4229882e362c1e9849e844b021c867812510e61394110d16b1bba0ecc05583de843312ec59a88108427337404b864304aa1712101c25714a107f6664806283f3165429541f58ba207ce23b861883cb137c60a81b30a9e38620f1cde921de006a0edc8e90199071622b858a8377042c31141ab811e246a0bac0611621051e65d81748227051c08941a3a29210a20cfc5b30965063e31385748313060c4db418585ea08ba0bcc2af11a9059601e809f02ca2214163817482cb027c7ab885702f221e48a98fad1fa215a444e85a110d2059444f4179990e027a0bac18f0079027e0bc809f1132034401e409f898622644508aed030a00f47b38379113a17f430c876b0ed21af47b2817510f2018444b809f02a106164508aed1132033c449801b08c61874668876b0eea1af436886e5007a228444285f71eae454c6458857113a21e42c985fd1992227c27b820d0b420bdc731886882f33a0c01e4175999243e40d48d7682e71b8c64a416b9d4e26a20abc2f71bc1053e00d875c81872be4061414d8bce343a076c36901da29220a2c5c51cc60c8442341399ae23f6c6ee413589d63564097cabf05b904a620b8d8b1c8604a481e412d991617842c641278bee000a034cbd31c46418a031c06310fa049c4fb806922a627c2034c06912c215644cb406390fa01a44f98063024f3f9c0934069824e04b403489f6825b049c7428477025e006c09389f30bfa206c47c8dab13e215ac0968cd30c4e45ac4fa412f824e04bc4fb8139028a27c409a81271f263a144f94145824e04bc4fb847721c60dd44f981a9028717f435c4139824e032c238875b024d04be3068d6c825b049c2c98a6913e9049e43e812f13ee049c36d89cb027227cc2a885fd0c2e1da438b87710d461dac386812d0036009c4f1917f070a0b6c62b845106be0d8c0a180b50fb61f7414886810c9a0a247a14143838e078a09cd153027904be09e8569027227cc7e8812e8273272c09c851f027a15a409380271396278c32a8457070a30140858c00825b04b47ab813c8273155443e412d975623e2093c13d024e06a406a4127a2c6049c4fb89cb10fa04e40a189f311f20514132826b137a04b43ef8316828b15742fe861703ca1dc20a1cf67027904b609389f7139621f42ae8139027a258430086170ed61af409689f309d23e6c6ac412d8286049e09e8569212a3f440968126827304f40a289f71fa205144fb813d0272049a0a2c1451395050e031887c827b272c09e89f70286051622f89e2828727c409e89f701b2272c2ab814301962d6c4de8dab0c3a23e43b587750e761b9435b81a91e861764342850c826b1dac09a8544828704d479c413d93e204f47df89cb13e204f44f9860d058a323c31289e3004e006c229858a827f06cc1358c350865018e03189f70aa625840e3851f059200c457580050366075c4f8406393ee154c4b0806311c223e2031c9f712c2071c30085531bd6424c17b87df00c5049e09f89f113e611cc43e8ea50ade049a09fc9f312c215a41b789cb057a278c1c2887d22d22fe209ec87d01b227dc09e85490a9e156c4f989cb0c163d6a09ec87d12c233ac4fa80d913ee04f44f99193024d04f62b2859f2186461c2e141398ac204ba09ac1b310f904be63c90131a260ea41a5812d84c23a5a093c9cb0aaa258430281c71e9606cc5b189f701521b243a382a91cda14b2092c4cf1631048627590fc823715841714111860a0522080d0510a31034606881010ad60324180410d80de3372080c0d1215a204426b8d07019205e207cc4e3082503460ba818701f2170406886430bce081a068c18702ea034407c85c503122dec6dc40f99a0e3372068c189135903266ee84eb20e217dc31b80c9046202ac29d40c987be37742758d0f2301030e1108e24816f450442881b710e101c61c083de80c3018403840ad8ada2d0a038c11f191618d42f282e680c30bbc03883cb015a36c403086370bca080c10881f907ad02b624a8db080e3322c2f1898a80c30bb47948061024218dc00080ad047208cc038805f0b8902b603082ed0c6e382479480ad04520f6a056c0010bca0bb470d8235233601c469d85c480c33ca417684950786018431b82ed0bca00041088e6705ce36d403880ac80c33ca41e383c3092a0184176801f00260a5c58a821105ce36d442380710472382477040ad85da08d411c83df03e6446a04fc5ff15da1f2c1de8c5a8137071c00240698c1a3222033c40d084900be17a80790192193a015c787096d009e01380671519) (ReplayFast.packedGroup 6 0x46e012805f064a00c406f876b0eea1b4433986e50236086c0d182f7063201ec0ac8597192d068e08d821b01be1dac33986d1004a017c1928031034601ec46781588347068c012805f064a00c430880d11f1e0ba432e415980b2015c0ac41a38236086c06f876b0ce61b44012805f064a00c402c8057107e06042718319119e160208dc0df0ed61b44012805f064a00c4652831922a60602088c2590435017e08d802500be06c40a487c10c02044455b411b8222009408d80d10346009402a87990f3610b43ca41a38222017c012805500ae018474181b102921f043ce87e10c0232040d181af0a9243a43d741ef836632020d8c02508ee044402f8b331b9a08f4725821a83471864012411ba2a63b0c10d411180be1dac08d81110da2068c0d8802502921b443398d69166601ea0d8c0251f4605220d1c06103010446088876a83133ebc3e041118ce61c8c3688025022206046b4807b166605220c0cef90fc1043639186d100aa01640c08ef9021906063688ef90fa90446012811105d6015402c88290f8a3274407411b9de6046a0b8c7a50e461af4358805500b2014c02b81a9043a0a6c31885930bb61f942468b2507961f6208dc76b0da2046c339805900ae3ba45998dcd0b2e01ec10d815989c6160208dc6d10d7a049c77c87a50f7e412c3c7410d8f8a1f6203ec1a30fa901ee77c87e480bf009402f80d10fe6036403d805f01a21fcc02a80570afe160c3e682970f4d01ee02f80d10fe6130c02a80590ff20a0c6b487a70ea6458c39487eb0f8a0a4a02fc07b00be3d5c3c881af0f4d01ee03d87f915da01f43f980df0ed61b440c08f570199037e0128aed01af08f430e407d9d32365c6b4407b804a015402b807b0fe60364640857f0f9901ee02a80571902415c3e6405f8fe606cc3c84029895230342078603070a116c820402580aa0164014805f0d5e1c8465e80251df220bc3f387c505de327440a4025824a009202fc02900f61eec012805f0ff6014c06888431c821e8a03dc07d00520bd4012805300ae01e47ab884301ae20bc03d87270ea235a442681f715de30b206bc07900a2047c63385dd108205640b883c303dd01f601480250fce3be436b872900f60494417407b8052015402c87c522c62052012c029106e01ec417807d0e561b6415e8029004a10c43e4407f9e7e197203ec05519ce209203dc0290312017c01487fb00f61eec02a80571df20abc64086d1019606a437086b680f700a410580250f9201ec0f587e680f7015402b8c81035e1e8a012c029106e014403d87bb00fa1f9c03f801b094220bc03c8d87100a047c06f80d7004901fe014805900ae1ccc4268d831eae210a03ec02900be0a7c3fd407b80be00a43fd807b0fce0be471787a280f70bbc014805300ae0acc36086831de23824421402980be046c6438d950bea01ec03f807d00a2015402b8609042e420c0d8810d1e123eec4b882951786096c559893704c62ee42d083d1178211fc26480290961096e190825a852b161c38e425b80a2025c0538158821b06c410b8d950c1217d402a805704b60a5463e8d71021a0b145de410d82b2014414e84bf02190a7685a8ebb0e990a560d88d95042e096c0ac816121061824028827b80de084a12dd0830c1217d438e858718fa058424891368363085c3048d950bea06c438e85871f7631f458391368363085c13d8af11e1225c40ad81b10645085e6ca85f5042e3b2414a8d950c12015402c8057177e1c7412d81a500b2015402b8bbf1b2a18242d0871c852b3654304805500b2015c14a8bbf1ae21c7214acd95042e09ee2fa8ec8842f18242fa805900a6015c5d488410e3a085c7848c7d1cb6161441a42178c12014c02c805717521c7442085f5226e096c0ad8b070b420d520d8c05300ae0b145d341819df21f3208dcd95023504ae23a812a8237046c23a80510257136c78e8ef7030215bc61f411b88f23214029805705de045410b81b10faa1f443eb84570256182c08d86210fc215241b0908e842f015402c87a90f4a3be436b87290f8a04943d6412b85de1f443eb805500a6086c1ca8385176204ac5e341b180aa015c64081b7035e03443ce405f80be12d40d8821700be060c13d917309ad0a0e02980571ad2360477841b18f461eec7418843042e0bcc0d8805500ae18dc0e08b4119022c8416f87e6842f017c0c18cfb052a1f9c02f848904ca060c02a805900a6015c3dd87a3035e085c41086af0bb60a0c39083ef105e0bfc24742959df21b4c63782950f763ff43d1429580be060c67d405f80a2015402c805f052a0aa44178c9f102a1f143928c6f053a1f9c175830b066a1f243d1904b0ce21eea14ec05900aa017c14a82a9105e327c40a87c5053a1caa15ecef90fcd0ace82587a2855f340c77c42a99cee0144163847b08e60aa440c88011016102c86387d91df21b4c3878fff1d0620a2154c051058e39dc23d847305521cac36c8ef9218e0aa439287190e1e1f543eb87d1081a12a47ff82db0fc210dc10d42a980aa01643e28c0d100d0a7636c8ef8831301843f3405f9c66017c3f38ef90daa1d4474188431ad21334426405f85d60c2c249811f1316134441d811905ca190c02f81890b0e37c214bc1b719010a56719883685271fbc09287f083a32ccc0e84291849e1e5a146c30d0d950a2e6798238804b)))) (q (q (ReplayFast.packedGroup 6 0x4d43a186c5027e2224483904b1f9a25aa09fcd952042014c086854d025e13f40e08bd9073211945ef8385116209ac498410d821a04be2b28e0c821b043406a8d951456250409f88c0821b014c2a48e0d021904a630181f882372c0472740d59cee03540aa831518fa046c085833a823716fc0858e7881ab17d408d812f217644d408d812f2176035409482f30679046e25a811b0252022404182f3188904d674c8ac912863b94461412f93a2341c1234129820e39da08dc0d521d904362ad854d118103b60ad815d1e11037e3048e4f0b4e159427940d59cee187c19785c8819f1554235405380ae033c01e80d523262b1c74280df021a014c2bf80ec80a7464c08d801b15823a1405c89ef1516137c554849b0c061154029410d8236464c74280b9166623a44d186490936043208dcde71d0a464c0bb88c5017203b42c1857f128a2d4c4f740df819e00f46f38e8523262b1c06f915703163774058843901d9037e8c98e85118a06cc06f8a2d01da18442bf89ef19921af4370813881db068407640dfa32623140d98e8501720dfc59988e9128a237406f40d580ae033c01e80d50a9215bc2b38acd158e02e44628591036601543a186c5199227bc80f88c503662b342c880b900aa1d0c3628cc913de41cc094849b1746046c4d14129918a164400d8cac81ab015c067803d1fce2b1c36680d51062455206ace8501722b342c8907300361d8c39f80d4821b2e8c46240d580aa2312067c0d101aa043453191530f6a3eb42b4916b14be16b47a7847322d6298427187b508a6051c0678a4500360b144bb8151050a102c46f869f06ba42ac48b410d8ad635140a680d121a6043414490a90172251456684e30576006c08e80cd13dd04762c982870a7904362b580d1051203a48b48eff01db02e446282c90136268a074c56b210e42842e380ec81ab0354074822e81ab298c163814680af015c74180d481d315ac87440d581aa00f45768b5b02f6052445f899f1eba0a143b587690d7a1b1c82d893f1d0a09dc67d8ac302ae27b206ac0d10661015e07480d5007a2bb40868e85023a27b432c828700ae3aa208ec0d9063e0ccc64e88a506e22bb408e8e891bba3cac0a183d11cfe032c20c411d88560472086caed021a27b46d5811d903623da086c287021a28a47428a2b16c606cc444410d8c56206c742810d01b2267c56182b5117d04367428aed0c22044400d810d023a04a42318cd1025e24fc2c98ac4825f10ac6c94129924a10ac542411d9ae2377417b82650cb63b142fe826082230c7c3088d0712f629dc8678225012d043655d842b1279035607480d50ad6343c70290a122d63d5206acf5701a2245c50289c914b6454c52f85fd01aa2914231861b0ed61af47fe816481ab245c30a80d5025e2984353809e81d304347ab810d007a03a40188ecf0475043682b803d15da03a40188319194a0434810811082370c6473185ad063e3e844ad411183a636ac7c48942821b24fc5148ac3158a430445f85fd0b263b0c10f8cd281d31854552857f03420364164899f1586026c45f40df9f5e06f2017c02f0cbe1ada06bc1c70aaa02a40d98cb0813b003c581407d9f5e1b04362873f0c6636843138ade80f712f425f8c6a80ef12f46e5405f817226bc43b903712cd016602c8efd0165016613f899880af032c87940558a9e3e5a029c62b050e43e43848c230d76141c6644051819600ba012c02500a21dac02981f30bfa086c8a98055004a01443b5805303e617fc23b8dab103d015601280510ed6014c0f985ff00b21eac01280510ed6014c0f985ff00f6015402b80e90fae1e540f7881e80b30094028876b00a607cc2fe91530435014e029878d004a01443b586010c3215248b5807a80a701ec01280510ed63b0c088405180a606a402c805100ee01ea028c05f00a21b440128ef90f7e180455b405f80a21b4401281f30bfe3be43eb405380be01f435e905700a501f602c80e900f5017e028802500be1b4435e8ef900f9017e02f81f280b3027402c80de813b016406b407d9f5e1efa02fc6bd182101662fc80510da2009402c8c8b03023e4c00e821a80b304d403d4053804a03640c4405180a21b44358807b00a6015c77c805f00b21e94778818109d605c46ac405980be0144368807b00b206a403e818106f20e5a03ec05100be01643688ef9013901663688ef9004a108c39186bd0e7601ec02a805905420a6c7d780cb0bb2176c2e887bf00fa11dc0c0850d183a0d743188129091a1f6204ec1b30f1d017e80f80518da201ec028811b013a3be43ea80e100be3d5c407405f804a027406c847702361dd4372880b0e461af4012805500b2017c0d4829b0b9a176c318848c813b046c3ba86e500f6056404e811d021a07dc2418376823b06a403d805101c20f2c36886bd0e76009414d818101b21764855847705c1027602c80550e461f1408e882900bf01ec012805f021a027406c411d823a01ea0accf570237037c06bc6b100be014c06b811b0f5239043c9411b81ae1ac402980571de2016402a87230f8a1eb4368807b1df2172c3d240df80f605d482b810c81af1c8c03d805500b2203c3e28175105101ee08d802515da01ec06b8d6880f701ec3b580de80f71c8c368811b004a2bb402a805900f636ac03087b7105a20ac3e285f91025035e3a7876d01ad) (q (ReplayFast.packedGroup 6 0x1e0430780b900361f1c0d9854f1f0d00163048a4300462b4c2b586110c1e45a404181270009008e01386091562102c30889a90c1e02e427e807d011611142238ba3038e06cc3358b3f16ae2d7c0118d2a80fb13f430486111352183c05c8a430732173c00d85fb01162e8c15681b30a9e18a4316862b129a01f402980e100c5022e30488cc810b07ec256407b87ee054202ece8305e63cb4179863716b6052402e831502b217e4579816f05e6021404580932286057419b807b15da04fc0818b9880bb0bcc79682f3193a01ec0ac805d017a033409d8d0705e6185404a863719ba170405980970c86190411e832f07ea2dd446d83d482770bcc0bf8c6300de395a05ec15905e601ec31b8c610bbe341c0ad817f18c601bc09d80bd05ae1b720adc5a505fa28ca02ec15b02fe37dc02e415b82b633ea0afc64507fa190a0adc15b02fe27440ad817f011e01720adc15f02b6022402e415f85e6386a0add0b100da0c2c03d875482b3380403d815902b60c4c18588f51dde01bc6cf415b83063804472848882b3060c700831511ca093a0a9c71f03f9054649b83d0829f113c321407b829e0544683807a82a3053c0bd84bd0a0a18fc6fb844e829f053c710814f0bd221220a7c061029e000c24e85e30bbe214c3228641216209e4184414f9c8a3a0c615885305e6341c576814f116a3cb467f9143019605fc037813a829f391403081491d0624645768125193e006c1134147824e04d2095cf5702a103ee301890481d7116c64940e98c2203aa06ec6291a8101560ac8a17110e015450a80dd2152051a06ec0dd12d2221c02a8a1502b2285c50d82c90062075c04d40dd910e015450a8159142e1fb401d80e902a618440958a1b08ee221c02a8a15141e28040ac8a17070a2834526847d180a17dc31b80dd04fa08c434e83de81bb286c0ac8a171bba171450c80a98b2e037202ac1b302b2285c02a854f110d015602a896901b2286c07d8a1902b2285c8c98a010152221a07dce990e7a1644313812b029d01560ac8a1709be056c50c859100aa331c50d405582b628642c88159142e221c02a87430d8a33244dc815f05da0a3c3068159142e054c3b3831918ea05e407d415f82b2285c0ad8a19110e153c095801b215d056e0ac8a17110e056c4818ee50e861b147fe857f1371056e0ad8d951435056e090876b0d7a15fc66489b88257221c0688a15036604ac50d815f12d204843b5873b01a228540ac8a170a96056c74c85831431057e0958a1b01a228540ac8503142d04ae3f6815f025628020afc0d1142a221c0ac8e37142e02a44b4415b81a22854481815b1436056450b88871dca1d0c362904b1c6e25a20adca15120616540ac8a170fea221a0acd153194a28540ad83191372456450d81210ed61af40ac8cc882b7454c50a80d922b2286a0acc1b3110d02a626f85550c0a02a4364874718fe39b485f4153910e051c50a81b30a3e280430487ed063e0b143128a0f149a0e145ed8dd3004607520a3c8870a3e28042b48fad028e3f346e489690ebe283a0a8c569010500162298ea505921e0400280b902d6071c0a6c78313350426850809719ba170c12a86428133071c30182851f5e1b0435d87490d8e14c2041c0990a2e179c04140998b9208bc8c040838bee147428b85ed227d00ee7e8814d0075010e64d8156807700ec11781dc807708bc632803b0212054409a861102a61c7406880430286290c18f85f70a22144c34e86b5060617cc04c820f0106069c1ed818d092e191415882b7176e2ebc5e581691789020e0a88513045e319409a86110d3a022404185f7007600e48988ec107b500ee308815102b214542fb85f10076066a0acc5ef1a0e05620abc31f012e02cc4d8904282131844117804302860c7c2fb808506423e3c25f815f02120afc2f7815682b30db428d41579a3239d428d41518c2205440cc815701d70c8407541579a0e428418f81df0b9100ee01d83de82a7034430881351f423e4418c82e91cc633740308c4c82a306548a985c6829b03440a1822f08f9051e0ca815282870de41ea8379028604d480d8417031a352c76041438bd20de480d413f8c8625cc2df8338826b3a0c275813504a20e4209ac5a109d6081c88840958122025418985af1c4d048609084770c3a04fc599823c8243048423b81d10c3904860f985fd0bfe11dc30e86150242290c74285010725048623b861d046a15fc0f985fd0bf60484208916309a504860f985fb08ee187411a8d7105ee17f42ff81211d0a22dc32c81bf1bba06cc09a8172827f18448678453046a16846f38d710b8a373c26d413598de1db40fa829a804b00940e7412f804a0732040c025010104360128270813b02745ba40d781a215c206ac1af2009023606b80d51b2a023465790430c1202bc10940d7826a3654810810d00a6153406b85951b421d0c36284fd038204bc06a839908ca3ec44b5886d0286264209ac13f0269050e135838517a904d60298399025e365409a9021021a035c23284fd0382035429c814702862f720a3cd9509fa04d40e090210a72014c1cc812f021a035c23280d50c3e2f6c0a1c385116209ac50e40d7826a04346ca80530c12035c648861f1c5a443400d8925038a24c209fc4531921035e6ca885d021a014c06b88e2826b45ac029810d0a9a04bc06a8d952042) (ReplayFast.packedGroup 6 0x2dcc01e803907362dba01cc5f70bf200e41c0834d18ca0f6a03fc0490bea00f42fc807f16e20e8404e407f809217d401e85f900fe2dbc1d3809d88fa2dd203fc5f70bf20d42024c0010b9201fc1dc804916e214cc694810709ad012600085c900fe0ee401e8b6b16e6029426185f70bf201241f2839b16de041c01c838109ae2cbc1a6840307b61bf461e812f16d901fe5b980010b92136c5ba809d00fe2dc204ec0ef07622dbc1d1803c80ff00045b985c9073e01b401e40778002171200cc5c900030004057824c8003341c03b80190bee0ee475180010382027403f8077003216fc2ef832f0c8501fe2fb85f900fe2dd40a48af2813b0b045ba80471685009658d8b3717222d645be8b8916120a9c051824b07ca0092049caf30f8d01de03b8253012501de03b809380020e4203bc5df0bca095400082b900ed01b607983b1077203f45898b7116ea111c04e40478bee17d42fc8781071206cc5798ab4803302bc02f806d013e017c00c85f70bea00040e0856d169202ac04980471d0a17d405c91690a4902ae2ef8108813f017c00c85f5141201b400090431a7e34047f68521017101b6000806c80bf17e401f40478c6a0b0403f827904e60a3444d40198032027c45183f30efe0f5200cc5f9007e17dc2ef85e50c6a17d4023800104fe3a8c0e0826f0ada428419a810913a2170449c864517262d1400c8211161e2cf4153805e808f02b40558046815b067450485df012e095412b8642813f024c0448a1080ff17dc2fa81c1015901de2fa82c90bee17e40e08b43007e15b2036c5f70bea1e2a017c0cb005d00f6036812b007901b603b803d007601fc036802c812b036c4d3407f807a01dc49080d11c12454c064814305de02e453a80230036274c271811c80ef3d5c01e406d819200f201fc06d005a017401185a11ae219040b0803f1b76377201fc02300da00b42d086411ae205846f38f3705de00fc08f8dad012e377403b83ce807f01b401682ef004616843208d7102c2379c01f8c8b1bba04b403785e10162443c073813680db01b42bf881b007e01b42bf80231ae20c842d08641063e16840d283f502ea130203ec5b7100501ce48c873680db01b401f807300fe206a036c05d007e006c090876b019a1af401d80570e6e22cc42d806d1192118c03e859111fa022e4328cc880fb11dc47d895100fa32942d382f7121e171203ec1210ed2253c27180fb126901b6090876b0d7a10ac2c989f91ffa234202bca6f0856246201fc02300fa015c18f897b0046433c06882f5030a30b470d80011832025c01f806d19e901f68678615005a379c01540579a0e0c7c4bd8023219e18546be80970067049408884e50afe45ac4c180d6805716842e085c50432084c12184db04b2088406b40238c12183c01180050bce16842c485c1078a41c406b8de712b5008e2ef8c2d0c12183c308800500460494016849b005602e404a90730bf609bc019803d00ae0d842a68c41050a1ecc4cd87111345015e4d78ab5050a115c1a3876e80673b3c002402d80ba00c2015c0d10009008e00280d1000a049430486110c1e008c05c849b131e2a6401588ae8047184400280d9035a184402e80d90062262402a85fb0c363e0c3b587750da21b9401189db00fa05b2011c2f9041a065c49440058c22183c2fd80050046017401880d900ae009c02a861b0ed61da43b986bd0e461b1c39a809f13122a5453d8e151f5e00b40458a850952363c67381b9081e1c6c019852721d5015e308802301b2017401880050036183c2fd85e700ae18a4206809f0c361dac3b487750e1a1c8c36386e5086a16842c483bd091a121c0a584a71a460bdc0598acf134a20cc5558a2f1ff631fc7c190931e3212bc19381c90142085408640b3981a265451084ab050a33dc6f2409f8046184402e8099819200c202bc61100ba00c4064861100ba00c404580570c1e179c2ef8f8b15762b0c5518a29133e0e14887871b1916079c63d8b9a80fb179c2f5807c812b137c2718ade8117179c2f48e8b0c72212203ecd790c76122a011c02300fa0324304860f017218444c788af038e17ec7ab8a9f125e020c271904b0a9215ac3608715082901f601186090c1e02e400286110bf617a403e80c91eae1d1404185490ad6022c1428095119a22ec43388d9013e220c20584e3031e26843b783bd118a129c24c4095812a27a449d8ab9055a0f2406a80f904ce09b42cc8dd0812b0a143a2840b012a23fc4ff87792095025620581c7012a24844ac838509c631643a3852e812b102c0e381af1ffa07fc36086bb0d461b1c87c81e118fe138c13282f712be2902045c8771336259c4da8f5709c623b407d86bb1ff901f60118f57026a0332011c5df0046322c30488d30c1227ec30889af0bbe206c31b895305e6174c51d402380460a14304860f0172137c2ef807d117622bc780888301f61aec14d8c2d205101f6304860f017200ac24d85d50a9e06cc26f85e700fa102c6758099153e165c745407d8c12183c05c854f0bce33ac2378ab880572e8c31681e48047182430786110bbe30b464588ed0b2a017a002c60914861844002823d01b229a457940058c121e043088005029a183c05c85e70bd2008c015910f0342079c04d82c9028e23a43e387a1036618ac6408ba3021e40f424d40238c12290c0c886270c12))) (q (q (ReplayFast.packedGroup 6 0x332c018c1b3110100be2d090b90095007604080d908ee013439d801d00b60f7c215835d1c8e1ee200ec0d9007e0204090876d08ee013439d802f09fa185485c80330856007409e88fd0b22391c06e835d013e002200ec02f010213f406c8057009a1af400e85910115007630a8033085600fc00e81210ed211dc39d84fd0e6e024c1ae843d0062027e0228d8b02620f7a049ce47208d020627e8615007e168485c801d0095019e30a80539a0e00ca026c76b02420362017c03f022a07ac06c40298c12159487b80df194a393c2d3825f0562014c040912907f201fa013c00d108a009c092817d00c204540118049219e013426b4027814201244fd902b001200345698a3b005200bc0d48cc90d761b0c39087130e6a009c54c809300cd009e03c82f501b629746d18163004d00a604f89fb050e002456985a1014642e455a8983007a02e401484f51341028e4a989fb050e003451d80231ae20bdc051409f93f6003451d8adf1036027c4a940a381ca234a050c061009227ec0068a3b12a605d456f809f8d4e234a04ec04505ea05d4137402788a6363c55a4017845204ca009c0150026005c01382990842011a046c2ab007d01466648ccb0352014203dd0b9007d0006000807a8017000400540858002205a040c001187501fe00082cc80db0004060405f800244da029c00122b5000e0008002808f00042f94045800218da018c0010012128464589471266018c27085ff03c5009e00a801709f5009606c800f80ba003c510805d001e25bc300803d004a28bc233861b0ed21c5c3b58723007e00c4013800922c605d2013c4670952103c6068c93077a453451b400f80ba00fc01880270f86003c013803f008a407c4b14045807a017401382cb008a00c42a48551046e26aa022c03f007a009c8b189a5050e119c05b8f42804f01740188573007a18040128027008e0be4240861b18f61a847bb876b0ed21dd402281410da21b1c37282d121d60c9c05d823f032607b405086a90d56330465b868f0226038c040838314f9011e013803f0073458c80f88fa804f0094300805d007e00c410580db0902186c3b586d10e46379c80f877b03b20ef480d83d3004e27940318c0d06ae0022013c2f91eee3f041684025822a00fa006c001185100260048e33001a00240138046801b00240468009025622fc029800d050a009449f80cf01ca38d456140259b2a0022006c00d004a0022006c00d0012009c6ca893e804f04ac004400d801204ac45f860d001a15fc6b8802705ee38ba006c001001204ac45f8ac50d4e322c013400980020024006803f055600e44cf81210eea1b943b586730da2184402f8a2922c624fc0368c8b027227b456281e90b26138c187403980a600240368551001a00fc8b1805f0072241c4b58c350ed60482019c97b14ee12e40198b66807301b402980090bfa154430c87750dca003401f9163055636ac471803900ef184409c406d801200fc8b1805300da155c00e8dab128101b60068009007e458c155805f1452267c49f8ac3024232943b5877505ee0c6435e86d10dca0c9c5e889ec801b002401f82ab00da01dc0068efb158501de0368009007e458c0298557003a40cc575406d80120a8c029855101b200360008009007e017c31b82ef0c02458c21182ab145224fc4f6828715d60be44048ea9036a1d9466b80b5001901860008c2c8073250c004805f006204843b5873b15da24fc723835d09c21af43b4803f1eca29fc47b90f90bfe00e202fc05d00130004645805f00a627bc14382ab22c601845638945193e18c40db8a2d19921b0435d86bd0e7e1d4465e86e1216602e4307800900d22b32017c02f0635017e02f801b00c300046458637103619244f782f3128a0a1c516806100762b1c032c5951c7101864f78287128a268c17c80e51189017e0008023106205f46168049219e135c614804d8432084c04384e5006616e2024c0011915011e0468a2880732a8c2158930806f00fc57691271ef6399201ac0011055009e09589ec804b04ac4cf40198c2215fc18c8f8f05d23e8473185ad00c229c4260400f88da0dec27c801f002a3bdc0c382fd0b4a021404b40098c1e04e2000c0770012012407b810b01fe000400783b1076e2e2c00c802716362e445c18b97016a02fa00cc009021603fc07b80010092003c1d88b8b020a135402f85f5098e2c74558400f80320004004863501fe042c07b80c517322c7c0e58b9c8003002431a800f0bee070401b8d4d01fe000414580f7014e37bc08280350092177c2f28d3b057e00e2007c0490002003c1dc85c8801f011c024805f0bee17d42fc8019004a003c1d883ad169e2e142178b2a801f011c012804d001d009600c805f008e45e40658049001200042fb86350bea2d345cc83b1076e2e445c48b830ada08e411980a7020a03dc12e8b371636050405a80bf172e34ec012853514cd013606580490012041407b80651a220e2200cc5490031011e0048047004f042c013404788a6002407f8aff10ea011a024cc65001203fc1b38105001100e6026800901ee042c00086350bea3c146838240804f03fc58440098002012401c85c9076e2dbc1dc8b7507622dc45b9800116d618d42fa85f900da2cbc06384cb004e10bc12480f116261e04004844704d2287a01cc07f16f200e45568b708073) (ReplayFast.packedGroup 6 0x60028e7708e6001400a856f000202248418e750385000600286091a0e005473b861f0ade0034095814f0b4200042df805921620f6c1ea806b00da0e0200ac3f1000900360068061000a04ac0e08011149e341c00a802302aa03b408c8117214e01d41ef4023800a04ac0178609004617142d78d07024636b404b8777193601bc03683db031a3d6486b80411d1d00be68380050c1236b410180290b7e053c07a4029800a009630481bb0c41008e7f38004802b048c0028609010a105c38e8209002a10740958045044608ac78f8070804316e456d8e20803f06dc66486c10d761d4465e828700d10016008866b00c20044026802b003e04d42d081c1009600842f380050b1242e46cc83cd0ae22f7c5e7852917c100866f385a11c4235c40b08ddd04aa36ec03e814e803f0044026800f09c6007c85c8143079a002c02580471c3200a200fc011009a138c015801b00460094010811d003d00960118011009a00bc012809b001a0b22017c011009a138c0d7859300a600bc07c8e110b2e383a029c011009a181482581e50d821aec00587490d8e020c63f854905ee387485f402980523324010402999d633240174011994a2a9c12a80531d0a046c727802b0052017477d827d0022327400d91530016386c04b83f503560f641a2800e802308b47cc801107ea0f6a008c847098237ec008405d994a2a9c12a8045065a0e4202dc04b1f09014e2d385c5194a011412a8231065a33a2015cd070056049408a8023219e086413d8e548057168401580030b8a00d417d8b7b04ea191a015c05b0b42034485c85c100a62c5c6f384ff219e00aa029c4ff00a5016e6f384ff0046433c029802a804f19e4230854f0041002e005802680af002c04e405180164622003c00b000d013600580b88097002c2b64047801609ba01fc00b138500e6005892e806f002c488403380161ef2018c00b11fd00be0058966805b002c3f44025801623b2010c00b1105007e0058866801f002c024874513fe0a1c0078021003a007a010c00b001a290402489ff050e034c0128f5700410096005800f009227fc1438745003f009c032881b12b1003e005800d148201244ff8287001e007c069802192b2039446c401f80160034520804913fe003c14f89b4803b3d5c01d400f801e0344155801a801f002c4ff801d001e006c17b800b217200f401391631cc62ae44ac85970252329405c401d8016213c092800909462a7c8b18032801f002c56c8611109e0a1c0078631003612840048197082e256480d857d06ba0de41b580271f9e06dc525829b09ba143a007c00f032e0066005803b04dd003e005820108c2256401d81b7004d002e007800b0c2a00fc064802e802f42e42b8400f8032005c00e800b154a003a00cc00b033e13c4818859f028a002c2cf801917f60a3c2f8861300be398a00cc07b0016067c309807f003213c40238017003e13c4309859f09de453c76c85c5060a108442f802107bd007e005819f0c2601fc27890310032011c20d859f09de17146b0866d10be3dca00cc00b033e006401f82f500f2025200cc4f12062021c04881f10755005e00584f11f32157c5fd8101018633c2005c03f005a04843b586bd001602348b18017019a054a00bc03f22c6019c016400b807e458c261802d02421dac35e8019003a033400f80250016164c7fe89f88017017400f8019004a22cc01f90b9007a00b409087690e2e00744a887b10072305c0658419001600c401b808900de0f4400b83de806f00743d8803f217200f402e831f02ae0a0408d89350b8a02a44a740318f6242e401e861107ba195c7e781571496011c08d8935001210244a784a901d5002e016831f0c2217b42f780310cae055c08d800b01d100c601f85ed087e00b430880171eaa2bdc6a54017807e42e409087750dca1dac3688615002e0bdc6528f8f0ae2336c7474017a2020ca40878163002d009601f84c3019a42e401e802d063e0174090876b0ce61db4308801d01ba01cc0048d07082e0464480809f0afa025c1b58fcf00de0f6c52583bd09ba00944a880390af2305c2cb80cb0b8a398c1aa82431d1d0096016812100ba1dac35e801d043e3ff44df401f828600fa00cc019003e009401d802c804b032400c401f9eae006600f803f21720064012401f807e023400e805d111a21fc143879f003e42e401e802508ce11dc09086111cfe09143b587750eda032c43086d10dca01dc18f88d10b2645b483180dd021e0bdc004801702be3d6200fc01f006200dc00e879f0c2a011417a8032806f0344018c01f02421dac35e801d118e415c03181fd035200da00fc05d013200740078ecf118d007601f801f1eea007200fc0d902421dac339873b08ee007400f86310b9a06a401884e117ae391a018c01f01b211dc31885cd02421dac04086d10d7a00740288030803f020406c81210ed61b4435e801d003e012c02889e68097036409082a50ed5007e03d803d003e189c2c8905c803f020406c81210ed61af402580d902421dac386807b007a3c8400f80810d7a11dc06580571992013202bc0cb18160072026c9df0062362c1ae8b4a803f0364090876b0d7a007c36880510039007e04080d902421dac23b801d05ea01e40268fc707be007c1ae907903522d2a026c0790e76032c2a283df06ba391c018404b8a8a)) (q (ReplayFast.packedGroup 4 0xa42006c0610056001c095856f000a004c5ad8015003a007c3048e21064205d4006401f85ee08142a488b3003e36843a186c502a6152410288b31b421d0c36287410e2600f414d85db1ffe323c02a401f937e242c51c8287083d0076002801316b60054304812b1cc635c42cb801d137e242c44680f9147100760038005002604ac2a48b5b040a00543048d71116636843a186c51cc6165c2b7803d199223bc09489ba802b001400980070c1204ac2a48011040a1fdc51b890d138200542ca8a891ae20d741908042802b223c51b89c121a228f2009c02b03d500160248004801b00ac2608c4d011e055a003c5c9001a001400e800d000a18447de80150056001c00d916b00260024314800d000a0044026800b0032012c0134015801a0014308827d2142341c423889104863e3c0ae85dc800f45ac8b18c9f001a00140128019001600440268013001218a4015804b000e1284013400f801e002c019801f0059004e00680050c2217246838dad002612fc18f81de802717240068005063e18446d68d071f1e0c840ef400d806a00ac8b580cc800b00a4000c0050c1200ac000800d002204ac00a8021002629942b7804e802b0014304800d0056008c7848c4d00290086000800d000a18240158020804700143048001156600566b68e752071) (ReplayFast.packedGroup 3 0x38001000a15bc632812b07be0f6c647834d139d00060038549002200ac02680490002018401d800b09be003c211801b0006003402d40038056003c211801b000e000c024800100c200ec18f86110032015c2d081391c4200240d286e1094e10341de8a30801f001c024800100c200ec0058011001e165400b8038801f01840248007000200ec02580070a92004402680490002018401d800d0056002c26f8f85002e006a006c00b0c56175c01880511fd5000e0248061000e00040068003007e00440268549006e00ec00584df0b2a059a001c0070056000c0ed80010c220c7c01d83111dd226c4599800f0b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25597 : (runProg 6 (evenMask 217) (s25597,get4 s25597 0) p25597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4483,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1070,Z5588,Z1070,Z1070⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7752 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z317 7),(R Z5111 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5759 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2300,Z3424⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5235,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1565,Z6118,Z1565,Z1565⟩,Z2570,Z3691⟩,⟨⟨(R u78 Z799 78),Z5452,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1762,(R Z6610 u104 104),Z1762,Z1762⟩,Z2745,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4600 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5619 u107 107),Z1103,Z1103⟩,(R Z2131 u107 107),(R Z3118 u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z5136 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5789 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2351 62),Z3509⟩,⟨⟨Z641,Z5256,Z641,Z641⟩,⟨(R u127 Z1598 127),Z6238,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2619,Z3733⟩,⟨⟨(R u65 Z853 65),Z5484,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z6926,Z1826,Z1826⟩,(R u127 (R u120 Z2853 120) 127),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4685,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5648,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2188 u110 110),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5167 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),Z5821,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2449 u107 107),Z3568⟩,⟨⟨(R u7 Z710 7),Z5287,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z6354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2662,Z3782⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5516,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R Z7338 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5683,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2253,Z3372⟩,⟨⟨(R Z514 u12 12),(R Z5213 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1495 u125 125),Z5864,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u57 Z2512 57),Z3615⟩,⟨⟨(R u71 Z751 71),Z5424,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z6442,Z1726,Z1726⟩,Z2694,Z3837⟩,⟨⟨(R Z992 u28 28),Z5549,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1977,Z7566,Z1977,Z1977⟩,(R u121 Z2951 121),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4556 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1075,Z5592,Z1075,Z1075⟩,Z2083,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z322 71),(R Z5119 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5764,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2318,Z3441⟩,⟨⟨(R u76 Z591 76),Z5240,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1582,Z6154,Z1582,Z1582⟩,(R Z2581 u58 58),Z3703⟩,⟨⟨(R u76 Z803 76),Z5467,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1788,Z6638,Z1788,Z1788⟩,(R (R Z2766 u118 118) u125 125),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4627,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5626,Z1108,Z1108⟩,Z2145,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z362 71),(R Z5151 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),(R Z5794 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2402,Z3521⟩,⟨⟨(R u78 Z683 78),Z5271,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6286,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2632,Z3739⟩,⟨⟨Z864,Z5492,Z864,Z864⟩,⟨Z1846,Z6976,Z1846,Z1846⟩,(R u120 Z2857 120),Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4703,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5666,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2204,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z436,(R Z5173 u84 84),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z5828,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2463,Z3574⟩,⟨⟨(R u7 Z719 7),Z5293,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2666,Z3789⟩,⟨⟨Z935,Z5524,Z935,Z935⟩,⟨(R u102 Z1903 102),(R Z7413 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z4363⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R Z5090 u84 84),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1187,Z5689,Z1187,Z1187⟩,(R Z2264 u12 12),Z3380⟩,⟨⟨(R u76 Z522 76),Z5217,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1499 u125 125),Z6038,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2535 121),Z3635⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5433,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1741,Z6490,Z1741,Z1741⟩,(R u120 Z2703 120),Z3858⟩,⟨⟨Z1032,(R Z5557 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z7589 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4571,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5609,Z1082,Z1082⟩,(R u57 Z2097 57),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z330 71),(R Z5123 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5770,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2332,Z3469⟩,⟨⟨(R Z620 u14 14),Z5245,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u127 Z1586 127),Z6182,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2586 u58 58),Z3712⟩,⟨⟨(R u1 Z817 1),(R Z5473 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u67 67),(R Z6674 u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u62 Z2777 62),(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,Z5633,Z1116,Z1116⟩,Z2154,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z5157 u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R Z5800 u107 107),Z1372,Z1372⟩,(R Z2425 u63 63),Z3528⟩,⟨⟨(R u78 Z695 78),(R Z5277 u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1640,Z6318,Z1640,Z1640⟩,Z2639,Z3757⟩,⟨⟨Z877,Z5499,Z877,Z877⟩,⟨(R u68 Z1854 68),Z7018,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u127 Z2862 127),Z4232⟩⟩,⟨⟨⟨Z194,(R Z5058 u84 84),Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5673 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2213,Z3323⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5179 u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1470 u30 30),Z5839,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2479 u64 64),Z3591⟩,⟨⟨(R u71 Z733 71),Z5299,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6410 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2674,Z3806⟩,⟨⟨Z958,Z5528,Z958,Z958⟩,⟨Z1923,Z7508,Z1923,Z1923⟩,(R u57 Z2941 57),Z4375⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5096 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1205 u56 56),Z5696,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u76 Z2283 76),Z3386⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5223,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1541 126),(R Z6062 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2544 121),Z3644⟩,⟨⟨(R u78 Z788 78),Z5439,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u102 Z1749 102),(R Z6542 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R Z2716 u84 84),Z3862⟩,⟨⟨Z1053,Z5566,Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R Z7593 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4591 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z5613,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u121 Z2117 121),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z334,(R Z5131 u84 84),Z334,Z334⟩,⟨(R Z1282 u90 90),Z5777,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2342 u110 110) u125 125),Z3475⟩,⟨⟨(R u78 Z629 78),Z5251,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u127 Z1592 127),(R Z6214 u104 104),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2608 u118 118),Z3719⟩,⟨⟨(R u65 Z845 65),(R Z5477 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6694,Z1818,Z1818⟩,Z2837,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4668,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1128 u118 118),Z5639,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2183 u110 110),(R u127 Z3254 127)⟩,⟨⟨(R u1 Z396 1),(R (R Z5161 u84 84) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R Z5812 u107 107),Z1389,Z1389⟩,(R u127 Z2435 127),Z3545⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5281 u107 107),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1656 u128 128),Z6338,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2652,Z3775⟩,⟨⟨Z887,Z5511,Z887,Z887⟩,⟨(R u68 Z1864 68),Z7295,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u127 Z2866 127),Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5678 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2245,Z3327⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5188 u84 84),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1481,Z5848,Z1481,Z1481⟩,(R (R Z2505 u104 104) u128 128),Z3596⟩,⟨⟨(R u71 Z742 71),Z5308,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2681,Z3825⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5544,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7520,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u57 Z2946 57),Z4391⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5103 u84 84),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1222,(R Z5754 u107 107),Z1222,Z1222⟩,(R u76 Z2287 76),Z3413⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5228,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1554,Z6086,Z1554,Z1554⟩,(R u121 Z2551 121),Z3651⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z5447,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u102 Z1755 102),(R Z6562 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2740,Z3868⟩,⟨⟨Z1060,Z5573,Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z7616,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2997 121) 126),Z4455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4492,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1072,(R Z5589 u107 107),Z1072,Z1072⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7764 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z318 71),(R Z5113 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5761,Z1235,Z1235⟩,Z2302,Z3425⟩,⟨⟨(R u76 Z588 76),Z5237,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1577 u63 63),(R Z6130 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2572,Z3692⟩,⟨⟨(R u78 Z800 78),(R Z5464 u107 107),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1770,Z6614,Z1770,Z1770⟩,Z2757,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4603 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R Z5620 u107 107),Z1104,Z1104⟩,Z2136,(R Z3119 u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5148 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5790 u107 107),Z1341,Z1341⟩,(R u62 Z2354 62),Z3512⟩,⟨⟨Z644,(R Z5268 u107 107),Z644,Z644⟩,⟨Z1600,Z6246,Z1600,Z1600⟩,Z2620,Z3735⟩,⟨⟨(R u65 Z854 65),Z5486,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z6955,Z1829,Z1829⟩,(R u120 Z2854 120),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4687,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5663 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2194,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5168 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5823,Z1427,Z1427⟩,Z2454,Z3569⟩,⟨⟨(R u7 Z713 7),Z5288,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z6362 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2663,Z3783⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5519,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),Z7340,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z4348⟩⟩,⟨⟨⟨Z247,(R Z5068 u84 84),Z247,Z247⟩,⟨(R u71 Z1175 71),Z5685,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2254,Z3373⟩,⟨⟨(R Z515 u12 12),Z5214,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1496 u125 125),Z5899,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2518 57),Z3616⟩,⟨⟨Z758,Z5425,Z758,Z758⟩,⟨Z1727,Z6446,Z1727,Z1727⟩,Z2695,Z3840⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z5552 u107 107),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1981 7),(R Z7568 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2952 121),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4559,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z5593,Z1076,Z1076⟩,(R u57 Z2086 57),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z324 71),(R Z5120 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5766,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2319,Z3443⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5241,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u127 Z1583 127),Z6162,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2582 u58 58),Z3707⟩,⟨⟨Z804,Z5468,Z804,Z804⟩,⟨Z1790,Z6642,Z1790,Z1790⟩,(R (R Z2767 u118 118) u125 125),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4631,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,Z5627,Z1110,Z1110⟩,Z2147,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z363 71),(R Z5152 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5796 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2403,Z3522⟩,⟨⟨(R u78 Z686 78),Z5272,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6294,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2634,Z3741⟩,⟨⟨(R u26 Z869 26),Z5494,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1847,Z6978,Z1847,Z1847⟩,(R u120 Z2858 120),(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4704,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u7 Z1146 7),Z5667,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,Z3318⟩,⟨⟨Z440,(R Z5174 u84 84),Z440,Z440⟩,⟨Z1447,Z5830,Z1447,Z1447⟩,Z2472,Z3575⟩,⟨⟨(R u7 Z720 7),Z5294,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z6382 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2668,Z3801⟩,⟨⟨Z938,Z5525,Z938,Z938⟩,⟨(R u102 Z1905 102),(R Z7449 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z2938 57),Z4364⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z5092 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1193,Z5691,Z1193,Z1193⟩,Z2279,Z3382⟩,⟨⟨(R u76 Z525 76),Z5218,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1530 126),Z6046,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2538 121),Z3637⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5435,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u102 Z1743 102),(R Z6494 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u120 Z2704 120),Z3859⟩,⟨⟨Z1044,Z5559,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z7590 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5610,Z1088,Z1088⟩,(R u57 Z2099 57),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z331 71),(R Z5128 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2334,Z3470⟩,⟨⟨(R Z621 u14 14),Z5248,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u127 Z1588 127),(R Z6194 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2589,Z3713⟩,⟨⟨(R u1 Z823 1),(R Z5474 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6678 u104 104),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u62 Z2781 62),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4649,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1124 u118 118),Z5634,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2157 u58 58),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z387,(R (R Z5158 u84 84) u107 107),Z387,Z387⟩,⟨Z1375,(R Z5802 u107 107),Z1375,Z1375⟩,(R Z2426 u63 63),Z3530⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5278 u107 107),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1646,Z6322,Z1646,Z1646⟩,Z2645,Z3760⟩,⟨⟨(R u26 Z879 26),Z5501,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1858,(R Z7097 u28 28),Z1858,Z1858⟩,Z2863,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5059 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5674 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2242,Z3324⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5181 u84 84),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R Z1471 u30 30),Z5841,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3593⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z6411 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2675,Z3808⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5530,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u102 Z1957 102),(R Z7512 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z2942 57),Z4376⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5097 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1210,Z5700,Z1210,Z1210⟩,(R u76 Z2284 76),Z3388⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z5225,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6074,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u121 Z2547 121),Z3645⟩,⟨⟨(R u76 Z790 76),Z5444,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1750 102),(R (R Z6550 u28 28) u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2719,Z3863⟩,⟨⟨Z1054,Z5567,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z7594 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u121 Z2964 121) u125 125),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4592 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),Z5615,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u121 Z2119 121),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z5132 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5779,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2344 u110 110) u125 125),Z3493⟩,⟨⟨(R u78 Z631 78),Z5252,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u127 Z1594 127),Z6218,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2611 u118 118),Z3722⟩,⟨⟨(R u65 Z847 65),(R Z5479 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6698,Z1819,Z1819⟩,(R Z2848 u56 56),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5641,Z1129,Z1129⟩,(R Z2185 u110 110),(R u127 Z3255 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z5163 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5817,Z1390,Z1390⟩,(R u127 Z2437 127),Z3563⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5283 u107 107),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1657 u128 128),Z6342,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2658,Z3776⟩,⟨⟨Z897,(R Z5512 u107 107),Z897,Z897⟩,⟨(R Z1865 u104 104),(R Z7322 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u127 Z2868 127),Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5064 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z5680,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2247,Z3333⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z5208,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1484,Z5853,Z1484,Z1484⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3612⟩,⟨⟨(R u71 Z745 71),Z5419,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2682,Z3830⟩,⟨⟨(R Z969 u67 67),Z5545,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z7524 u28 28),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u57 Z2947 57),Z4393⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5105 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),(R Z5755 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u76 Z2288 76),Z3415⟩,⟨⟨(R u76 Z582 76),Z5229,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1556,Z6102,Z1556,Z1556⟩,Z2556,Z3663⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z5448,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R u102 Z1756 102),(R Z6566 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2741,Z3873⟩,⟨⟨Z1062,Z5575,Z1062,Z1062⟩,⟨(R u71 Z2022 71),Z7639,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4553 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1073,Z5590,Z1073,Z1073⟩,⟨(R Z2055 u56 56),Z7828,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),(R Z5115 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5762,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2310,Z3427⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5238 u107 107),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1580,Z6142,Z1580,Z1580⟩,Z2576,Z3694⟩,⟨⟨(R u76 Z801 76),Z5465,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,Z6622,Z1773,Z1773⟩,Z2758,Z3878⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4615 u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1105,(R Z5621 u107 107),Z1105,Z1105⟩,Z2141,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z5149 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,(R Z5791 u107 107),Z1355,Z1355⟩,(R u62 Z2360 62),Z3515⟩,⟨⟨Z651,Z5269,Z651,Z651⟩,⟨Z1606,(R Z6254 u28 28),Z1606,Z1606⟩,Z2623,Z3737⟩,⟨⟨(R u65 Z856 65),Z5488,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z6961 u28 28),Z1830,Z1830⟩,(R u120 Z2855 120),Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5664,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2196,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5170 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),Z5824,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2459,Z3570⟩,⟨⟨(R u7 Z714 7),Z5290,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),Z6366,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2664,Z3784⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5522,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1900 102),(R Z7358 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z4351⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5069 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1182,Z5687,Z1182,Z1182⟩,Z2256,Z3375⟩,⟨⟨(R Z518 u12 12),Z5215,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1497 u125 125),Z5939,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2524 57),Z3619⟩,⟨⟨Z768,Z5427,Z768,Z768⟩,⟨(R Z1734 u38 38),(R Z6454 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u120 Z2697 120),Z3841⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z5553 u107 107),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1984 7),(R Z7578 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2953 121),Z4407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,Z5596,Z1077,Z1077⟩,(R u57 Z2089 57),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z325 71),(R Z5121 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5768,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2320,Z3445⟩,⟨⟨(R u76 Z595 76),Z5242,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1584,Z6174,Z1584,Z1584⟩,(R Z2584 u58 58),Z3708⟩,⟨⟨Z811,Z5469,Z811,Z811⟩,⟨Z1797,Z6646,Z1797,Z1797⟩,(R (R Z2769 u118 118) u125 125),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,Z5630,Z1113,Z1113⟩,Z2149,(R u62 Z3181 62)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5153 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1365 u28 28),(R Z5797 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2406,Z3524⟩,⟨⟨(R u78 Z690 78),Z5273,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1634,Z6302,Z1634,Z1634⟩,Z2635,Z3754⟩,⟨⟨(R u26 Z873 26),Z5495,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u68 Z1848 68),Z6988,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u127 (R u120 Z2859 120) 127),Z4223⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4715,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u7 Z1148 7),Z5668,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2210,Z3319⟩,⟨⟨(R u26 Z450 26),(R Z5176 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1461,Z5833,Z1461,Z1461⟩,(R Z2475 u64 64),Z3579⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2669,Z3803⟩,⟨⟨Z940,Z5526,Z940,Z940⟩,⟨Z1911,(R Z7491 u28 28),Z1911,Z1911⟩,(R u57 Z2939 57),Z4371⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5094 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1194,Z5693,Z1194,Z1194⟩,(R u76 Z2281 76),Z3384⟩,⟨⟨Z531,Z5220,Z531,Z531⟩,⟨(R u126 Z1535 126),Z6050,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2541 121),Z3641⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z5436,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u102 Z1744 102),(R Z6534 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2706,Z3860⟩,⟨⟨Z1046,Z5560,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z7591 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4583,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z5611,Z1089,Z1089⟩,Z2105,Z3071⟩,⟨⟨(R u71 Z332 71),(R (R Z5129 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5774,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2336,Z3471⟩,⟨⟨(R u78 Z626 78),(R Z5249 u107 107),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u127 Z1589 127),Z6202,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2602,Z3715⟩,⟨⟨(R u65 Z840 65),(R Z5475 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6682 u104 104),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u62 Z2790 62),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4655,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1126 u118 118),Z5636,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R Z2159 u58 58),(R u126 Z3206 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5159 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5805 u107 107),Z1381,Z1381⟩,Z2429,Z3531⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5279 u107 107),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1654 u128 128),(R Z6330 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2646,Z3762⟩,⟨⟨(R u26 Z881 26),Z5504,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u68 Z1859 68),(R Z7217 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2864,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5675 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2243,Z3325⟩,⟨⟨(R u76 Z470 76),(R Z5183 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1472 u30 30),Z5843,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2503 u110 110) u128 128),Z3594⟩,⟨⟨(R u71 Z739 71),Z5303,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2676,Z3823⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5542 u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z7515,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u57 Z2943 57),Z4383⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5098 u84 84),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u120 Z1212 120),Z5703,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2285,Z3390⟩,⟨⟨(R u76 Z578 76),(R Z5226 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6078,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u121 Z2548 121),Z3647⟩,⟨⟨(R u76 Z791 76),(R Z5445 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1752,(R Z6554 u28 28),Z1752,Z1752⟩,Z2725,Z3864⟩,⟨⟨Z1056,Z5568,Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R Z7595 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4596 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z5617 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 Z2126 121),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z5133 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5781,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2345 u110 110) u125 125),Z3503⟩,⟨⟨(R u78 Z632 78),Z5253,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u127 Z1595 127),Z6222,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2612 u118 118),Z3725⟩,⟨⟨(R u65 Z849 65),Z5481,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z6702,Z1820,Z1820⟩,(R (R Z2849 u56 56) u63 63),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5643,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2186,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z418 65),(R Z5165 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5818,Z1391,Z1391⟩,(R u127 Z2441 127),Z3564⟩,⟨⟨Z705,Z5285,Z705,Z705⟩,⟨(R Z1658 u128 128),Z6350,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2660,Z3778⟩,⟨⟨Z909,Z5514,Z909,Z909⟩,⟨Z1871,(R Z7333 u28 28),Z1871,Z1871⟩,(R u127 Z2869 127),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5065 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5681,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2248,Z3339⟩,⟨⟨(R u76 Z481 76),Z5210,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1485,Z5855,Z1485,Z1485⟩,Z2507,Z3613⟩,⟨⟨(R u71 Z746 71),Z5421,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6438,Z1712,Z1712⟩,Z2686,Z3833⟩,⟨⟨Z971,Z5546,Z971,Z971⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7548,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R u57 Z2948 57) u58 58),Z4395⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5108 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1224 120),(R Z5756 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2289 u107 107),Z3417⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5231,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1558,Z6110,Z1558,Z1558⟩,Z2560,Z3689⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z5449,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u102 Z1757 102),Z6586,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2743,Z3874⟩,⟨⟨Z1064,Z5579,Z1064,Z1064⟩,⟨(R u71 Z2023 71),(R Z7744 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57),Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4555 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1074,Z5591,Z1074,Z1074⟩,(R (R Z2056 u38 38) u56 56),(R u57 Z3034 57)⟩,⟨⟨(R u71 Z321 71),(R Z5117 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5763,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2316,Z3430⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z5239,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1581,(R Z6150 u104 104),Z1581,Z1581⟩,Z2579,Z3696⟩,⟨⟨(R u76 Z802 76),Z5466,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1787,(R Z6634 u104 104),Z1787,Z1787⟩,Z2761,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4616 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,Z5625,Z1107,Z1107⟩,Z2143,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5150 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1358,(R Z5792 u107 107),Z1358,Z1358⟩,Z2401,Z3519⟩,⟨⟨(R u78 Z680 78),Z5270,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6278,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2629,Z3738⟩,⟨⟨Z859,Z5490,Z859,Z859⟩,⟨Z1832,(R Z6972 u28 28),Z1832,Z1832⟩,(R u127 (R u120 Z2856 120) 127),Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4695,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5665,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2198,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5172 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),Z5826,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2461,Z3572⟩,⟨⟨(R u7 Z716 7),Z5292,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1669 1),Z6370,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2665,Z3786⟩,⟨⟨Z926,(R Z5523 u107 107),Z926,Z926⟩,⟨(R u102 Z1902 102),Z7379,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z4356⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5071 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1183,Z5688,Z1183,Z1183⟩,Z2259,Z3376⟩,⟨⟨(R u76 Z520 76),Z5216,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1498 u125 125),Z6034,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2525 57),Z3620⟩,⟨⟨Z778,Z5429,Z778,Z778⟩,⟨(R u102 Z1739 102),Z6478,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u120 Z2698 120),Z3854⟩,⟨⟨Z1023,(R Z5555 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z7588 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4567,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z5608 u107 107),Z1079,Z1079⟩,(R u57 Z2095 57),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z326 71),(R Z5122 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),Z5769,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2321,Z3446⟩,⟨⟨Z599,Z5243,Z599,Z599⟩,⟨Z1585,Z6178,Z1585,Z1585⟩,(R Z2585 u58 58),Z3710⟩,⟨⟨(R u1 Z814 1),Z5471,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6650,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R (R Z2770 u118 118) u125 125),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4643,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5632,Z1114,Z1114⟩,Z2151,(R u62 Z3182 62)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5155 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1369,(R Z5798 u107 107),Z1369,Z1369⟩,Z2412,Z3527⟩,⟨⟨(R u78 Z692 78),Z5275,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1637,(R Z6310 u28 28),Z1637,Z1637⟩,Z2637,Z3756⟩,⟨⟨(R u26 Z875 26),Z5497,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1853 68),(R Z6997 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u127 (R u120 Z2860 120) 127),Z4231⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4716,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1149 7),Z5670,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2212,Z3321⟩,⟨⟨(R u26 Z460 26),(R Z5178 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1469 u30 30),Z5838,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2477 u64 64),Z3589⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2670,Z3805⟩,⟨⟨Z943,Z5527,Z943,Z943⟩,⟨Z1914,Z7499,Z1914,Z1914⟩,(R u57 Z2940 57),Z4373⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R Z5095 u84 84),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1196,Z5694,Z1196,Z1196⟩,Z2282,Z3385⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5222,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6054,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u121 Z2542 121),Z3642⟩,⟨⟨(R u78 Z787 78),Z5437,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1746,(R Z6538 u28 28),Z1746,Z1746⟩,(R u120 Z2709 120),Z3861⟩,⟨⟨Z1051,Z5564,Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4584,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1097 u30 30),Z5612,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u121 Z2115 121),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5130 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1280 121),Z5775,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2339,Z3472⟩,⟨⟨(R u78 Z628 78),Z5250,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1591,Z6206,Z1591,Z1591⟩,(R Z2607 u118 118),Z3716⟩,⟨⟨(R u65 Z843 65),(R Z5476 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6690,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2825,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4667,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1127 u118 118),Z5638,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2177,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5160 u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5809 u107 107),Z1384,Z1384⟩,(R u127 Z2430 127),Z3534⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5280 u107 107),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1655 u128 128),Z6334,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2649,Z3763⟩,⟨⟨(R u26 Z882 26),Z5509,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1860 68),(R Z7253 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u127 Z2865 127),Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5061 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5676 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2244,Z3326⟩,⟨⟨(R u78 Z473 78),(R Z5185 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1475,Z5845,Z1475,Z1475⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3595⟩,⟨⟨(R u71 Z740 71),Z5305,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6423,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2680,Z3824⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5543,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z7518,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u57 Z2944 57),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5100 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u120 Z1217 120),(R Z5753 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u76 Z2286 76),Z3412⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z5227,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1553,(R Z6082 u104 104),Z1553,Z1553⟩,(R u121 Z2550 121),Z3649⟩,⟨⟨Z794,Z5446,Z794,Z794⟩,⟨Z1754,(R Z6558 u28 28),Z1754,Z1754⟩,Z2735,Z3866⟩,⟨⟨Z1058,Z5570,Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z7596 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4599 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R Z5618 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 Z2128 121),Z3117⟩,⟨⟨(R u7 Z338 7),(R Z5134 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5784,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R Z2346 u110 110) u125 125),Z3505⟩,⟨⟨(R u78 Z635 78),Z5254,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u127 Z1597 127),Z6226,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2613,Z3732⟩,⟨⟨(R u65 Z851 65),Z5482,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6920,Z1823,Z1823⟩,(R u120 Z2852 120),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5645,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2187 u110 110),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z421 65),(R Z5166 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5819,Z1393,Z1393⟩,(R u127 Z2443 127),Z3566⟩,⟨⟨(R u7 Z707 7),Z5286,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z6351,Z1659,Z1659⟩,Z2661,Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5515,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),Z7337,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u120 Z2911 120),Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5682,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2250,Z3341⟩,⟨⟨(R u78 Z484 78),Z5212,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1487,Z5858,Z1487,Z1487⟩,(R u57 Z2509 57),Z3614⟩,⟨⟨(R u71 Z749 71),Z5423,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,Z6439,Z1714,Z1714⟩,(R u120 Z2693 120),Z3835⟩,⟨⟨Z974,Z5547,Z974,Z974⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z7550,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u121 Z2949 121),Z4396⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5109 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1228 120),(R Z5757 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2295,Z3422⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5233,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1559,Z6114,Z1559,Z1559⟩,Z2567,Z3690⟩,⟨⟨(R u78 Z798 78),Z5450,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1758,Z6594,Z1758,Z1758⟩,Z2744,Z3875⟩,⟨⟨Z1067,Z5582,Z1067,Z1067⟩,⟨(R Z2052 u38 38),(R Z7750 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3021 57),(R Z4480 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25597 ok25597)
