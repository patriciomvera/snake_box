import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 1144046255204073496) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559201) (lf 9371981942711529554020) (lf 12953559201) (lf 12953559201)) (node (lf 9076870067985174806694) (lf 7305649325995941199894) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1188963496839159814) (lf 3424633) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879637157) (lf 128654404042796) (lf 11879637157) (lf 11879637157)) (node (lf 972888033719779464) (lf 1103473179177041956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8855513644349823500462) (lf 8781623065464292442182) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 1116987274916986924) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 6493929528659879837704) (lf 52232775720983) (lf 52232775720983)) (lf 2105581)) (node (node (lf 48930482233365) (lf 1026938371845161046) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499191) (lf 1117012567778066522) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 828743704692031500) (lf 17114587351) (lf 17114587351)) (lf 3227927))) (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 105563585773596) (lf 6644097059) (lf 6644097059)) (node (lf 5570650179) (lf 1103472077786349576) (lf 5570650179) (lf 5570650179)) (node (lf 131407411765419) (lf 828750302701420570) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887580933094851559428) (lf 85771235328024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 1103490772168654896) (lf 129207314768067) (lf 129207314768067)) (lf 974947)) (node (node (lf 10134659219) (lf 1026920777309929483) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 8855464076158700388406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804653068487) (lf 6125039683181291503624) (lf 135804653068487) (lf 135804653068487)) (lf 17249067257)) (node (node (lf 14698127515) (lf 1117018060974129252) (lf 14698127515) (lf 14698127515)) (node (lf 12416639157) (lf 126458199326806) (lf 12416639157) (lf 12416639157)) (node (lf 140752388292768) (lf 7453205258689818394636) (lf 140752388292768) (lf 140752388292768)) (lf 3326241))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 8486484144393913319452) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495683) (lf 134702523580428) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 7453250307880231714852) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 136348502523928) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 1026930678283665460) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103503967784779846) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 810733704834072708) (lf 1080969473014235200) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16174817457) (lf 125357211287616) (lf 16174817457) (lf 16174817457)) (node (lf 14564384969) (lf 7453232278088559411208) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 88521223397517) (lf 109963242799128) (lf 88521223397517) (lf 88521223397517)) (node (lf 12013887643) (lf 128658296356966) (lf 12013887643) (lf 12013887643)) (node (lf 15772442819) (lf 7453160227091591118868) (lf 15772442819) (lf 15772442819)) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3539307) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8855256905078282829868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 1103478675795738646) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090831) (lf 891803991053746214) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 819749699509993516) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 8486529193584326639668) (lf 130304007577741) (lf 130304007577741)) (node (lf 184725470322704) (lf 7453115184498247565320) (lf 184725470322704) (lf 184725470322704)) (lf 16712130743)) (node (node (lf 84023517546408279781031942) (lf 14630838362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 8855473088855513284672) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 909828288926007304) (lf 122060489179290) (lf 122060489179290)) (lf 3293453)) (node (node (lf 2080595991) (lf 15301640216) (lf 2080595991) (lf 2080595991)) (node (lf 12953510047) (lf 9371981935014948159574) (lf 12953510047) (lf 12953510047)) (node (lf 6912794663) (lf 828755799856988180) (lf 6912794663) (lf 6912794663)) (lf 3522871)))) (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 8043555121041219354652) (lf 10805829789) (lf 10805829789)) (node (lf 17248559281) (lf 9372063007504822370404) (lf 17248559281) (lf 17248559281)) (node (lf 8121098341) (lf 6494019608349008805910) (lf 8121098341) (lf 8121098341))) (node (node (lf 900799099506311300) (lf 3539321) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879637129) (lf 8412697176895033917484) (lf 11879637129) (lf 11879637129)) (node (lf 118760746287240) (lf 1103490771363348516) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 8781650096957661364312) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 128655075131446) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7969669054559328321544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1941693)) (node (node (lf 10330573015638421454856) (lf 1080981567373705302) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512780695877238806) (lf 1117018065336205412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 666609716033650700) (lf 122610245099727) (lf 122610245099727)) (lf 3408153))) (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1026930676673052700) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 134702523547656) (lf 15235326147) (lf 15235326147)) (node (lf 1062978719843958954) (lf 828753601639006240) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9731940485) (lf 13422878744) (lf 9731940485) (lf 9731940485)) (node (lf 10994736874783047434250) (lf 8486322028001467220020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906463885) (lf 1103512762401538096) (lf 15906463885) (lf 15906463885)) (lf 2023669)) (node (node (lf 10403111059) (lf 1080963975187660854) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9150620988537844842550) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571270) (lf 6125057697579801018376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 8043492070650799079562) (lf 1080990363466727526) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 139652339056726) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 8855473069064303984668) (lf 12148056227) (lf 12148056227)) (node (lf 13490495621) (lf 1103472078591655956) (lf 13490495621) (lf 13490495621)) (node (lf 62129856897071) (lf 891813892295540772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 819740903416971292) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 117659824472116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 134706147213392) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 810733704834072708) (lf 117661166649351) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 6494019600652427411464) (lf 136354006221000) (lf 136354006221000)) (lf 3547567)) (node (node (lf 103914654638229) (lf 12885426200) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548461) (lf 131957099724906) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 6272586620770541846548) (lf 6778560549) (lf 6778560549)) (lf 3211569))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 8412580083304722071596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 1103500666028621846) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192058031) (lf 8781442906086034505770) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 109962705862667) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 8855473082258443518004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 5534689829625983565832) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 819742003734659206) (lf 15301959780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347742228) (lf 9150666030031676768320) (lf 169328347742228) (lf 169328347742228)) (node (lf 23354621980) (lf 7453376393276635529224) (lf 23354621980) (lf 23354621980)) (lf 3244303)) (node (node (lf 10805829783) (lf 16643981336) (lf 10805829783) (lf 10805829783)) (node (lf 2089135) (lf 9150612001129799385178) (lf 2089135) (lf 2089135)) (node (lf 131407143526599) (lf 972878684514615316) (lf 131407143526599) (lf 131407143526599)) (lf 3440961)))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 98966515908636) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 9372063008604333998182) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925227) (lf 972878684648833046) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 8855464070661142249516) (lf 12416491657) (lf 12416491657)) (node (lf 12175328513094792527882) (lf 134702523793446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7583965233)) (node (node (lf 792721505079361672) (lf 1116991672695062580) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 8412679167994082541622) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 6051225685288554807304) (lf 122610110881991) (lf 122610110881991)) (lf 210015244697710)) (node (node (lf 85232590831888008332066826) (lf 1144031962157006934) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 1117019164847833190) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699579599) (lf 6051207673089068548108) (lf 140202699579599) (lf 140202699579599)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 128653330300956) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 134699301863432) (lf 14161633475) (lf 14161633475)) (node (lf 1941739) (lf 8781442900588476366880) (lf 1941739) (lf 1941739))) (node (node (lf 95118293049477) (lf 1138712) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 900825490670485556) (lf 15772000427) (lf 15772000427)) (node (lf 15839346828) (lf 16443179088) (lf 15839346828) (lf 15839346828)) (lf 2023651)) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 13423345728) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061472918) (lf 7453223270889304653832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105537)) (node (node (lf 2214830107) (lf 1117024658043895920) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 131956025983066) (lf 16711688377) (lf 16711688377)) (node (lf 106993846205060452603936802) (lf 891813890684928012) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 9372062967922403770396) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 882806693175001126) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 963856091224653852) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 128654940913716) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 5534653800828964536328) (lf 16040714443) (lf 16040714443)) (lf 8523800663)) (node (node (lf 47830433718291) (lf 126457260105830) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482931) (lf 8486484164185122619456) (lf 1482931) (lf 1482931)) (node (lf 6107586635) (lf 8191120055436793167880) (lf 6107586635) (lf 6107586635)) (lf 3227913)) (node (node (lf 846764701413228692) (lf 1638424) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559197) (lf 139654083887216) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820260036) (lf 6272613642368306118676) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375413))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 981894681473007660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 1103473178908606496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411994831) (lf 1071957878195994672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 963864887586111532) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 9372062981116543303732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 828743704423596040) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 15704342539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447589) (lf 15436677222) (lf 103916265447589) (lf 103916265447589)) (node (lf 12913148743045081579550) (lf 8191264170624869285896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490065)) (node (node (lf 1302683) (lf 1053967664244621336) (lf 1302683) (lf 1302683)) (node (lf 1144019870683611294) (lf 8855491117547673960538) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 135805726941351) (lf 6125012669280108625942) (lf 135805726941351) (lf 135805726941351)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3293521) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 900819991501651996) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 8191246163922941165590) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 3473791) (lf 1400971) (lf 1400971)) (node (lf 96768164659336) (lf 9150666019036560490540) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772278987) (lf 1103512761730449446) (lf 15772278987) (lf 15772278987)) (lf 1153054011731837104)) (node (node (lf 3422724115) (lf 864791193341919286) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 8855419040162426601526) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 828747002958528520) (lf 119311441649815) (lf 119311441649815)) (lf 17114783983)) (node (node (lf 10671595675) (lf 1035953267681312868) (lf 10671595675) (lf 10671595675)) (node (lf 16577388711) (lf 1117024662405972080) (lf 16577388711) (lf 16577388711)) (node (lf 17248805025) (lf 828747003226963980) (lf 17248805025) (lf 17248805025)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 8043744272225569259548) (lf 29140078338083) (lf 29140078338083)) (node (lf 178125514752004) (lf 1103472078054785036) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175177901) (lf 1071957877122252832) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 126452897726488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 9150449850652492824628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1103490773510832196) (lf 5436465227) (lf 5436465227)) (lf 1859763)) (node (node (lf 29139004497941) (lf 12886040640) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 1117002671636545600) (lf 106114751766673) (lf 106114751766673)) (node (lf 189124053770326) (lf 6494001586253917896712) (lf 189124053770326) (lf 189124053770326)) (lf 3227907)) (node (node (lf 2214830093) (lf 109961631989784) (lf 2214830093) (lf 2214830093)) (node (lf 12684976283) (lf 128658162139236) (lf 12684976283) (lf 12684976283)) (node (lf 15369789603) (lf 6124994653782087483412) (lf 15369789603) (lf 15369789603)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504854511622) (lf 1103466581167652886) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361578709332299202606) (lf 972878685722574886) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 8412697181293080428596) (lf 103915460059277) (lf 103915460059277)) (node (lf 184723389923344) (lf 6124949611188743929864) (lf 184723389923344) (lf 184723389923344)) (lf 7986667575)) (node (node (lf 84022336846697872777953286) (lf 139651399606398) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8634103152771341254720) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 792708306576998408) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 1302559) (lf 136352864600088) (lf 1302559) (lf 1302559)) (node (lf 1581239) (lf 9150566962934502342742) (lf 1581239) (lf 1581239)) (node (lf 1099008066820014244) (lf 7969714097152671875092) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522869))) (node (node (node (lf 9739988966106397196292) (lf 3539315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 117659287601196) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 1103490771094913056) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452495) (lf 130854232637520) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 1035922481624170540) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 13423263798) (lf 7449485359) (lf 7449485359)) (node (lf 981902380672499858) (lf 5903633718300100444168) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445854497302812229816)) (node (node (lf 18143619768329) (lf 16644104312) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 17047289982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070927) (lf 6051198665889813790732) (lf 14967070927) (lf 14967070927)) (lf 3277077)) (node (node (lf 1826975) (lf 1080990361923141656) (lf 1826975) (lf 1826975)) (node (lf 175926222913568) (lf 9372026973210245202010) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846502) (lf 7969714098252183502870) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 10625473221738958618640) (lf 1144050653250650136) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953526449) (lf 9150639028225121796196) (lf 12953526449) (lf 12953526449)) (node (lf 7584145509) (lf 828753600967917590) (lf 7584145509) (lf 7584145509))) (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 12416508069) (lf 131952938975276) (lf 12416508069) (lf 12416508069)) (node (lf 110514207752328) (lf 1103475378200330276) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372026984762365821102) (lf 8781650087062056714310) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849055752) (lf 1144008871808172043) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 828744803935240200) (lf 48934106488855) (lf 48934106488855)) (lf 2105533)) (node (node (lf 48929945329673) (lf 1026938372113596502) (lf 48929945329673) (lf 48929945329673)) (node (lf 1396146124410372118) (lf 1144034165542338650) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14967038111) (lf 7231790286609372577804) (lf 14967038111) (lf 14967038111)) (lf 3277079))) (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8043645193033766928412) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1103473177297993736) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690250) (lf 7305631313796454940698) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9887652990688889487364) (lf 94567328481304) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 7896026217641687826484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478159274122) (lf 1103492971191943216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974899)) (node (node (lf 10403094675) (lf 1026920779927552054) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 9150611981338590085174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 828750301493461000) (lf 122609976533143) (lf 122609976533143)) (lf 17249067249)) (node (node (lf 120407194820755) (lf 1117018061242564708) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 128657222615126) (lf 136901614297269) (lf 136901614297269)) (node (lf 17181687968) (lf 828752500785184780) (lf 17181687968) (lf 17181687968)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8855419025868775440412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 134699570298892) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929895) (lf 828759099465662500) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 136348770959384) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 1035937877538422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103512763877933126) (lf 6375989323) (lf 6375989323)) (lf 2007221)) (node (node (lf 85771907383428) (lf 1116998270033264704) (lf 85771907383428) (lf 85771907383428)) (node (lf 16174686353) (lf 126456722931776) (lf 16174686353) (lf 16174686353)) (node (lf 16711885015) (lf 747672310303211528) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 86322065875085) (lf 12080021528) (lf 86322065875085) (lf 86322065875085)) (node (lf 103366039781530) (lf 131956831289446) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772442787) (lf 7969669061156398088212) (lf 15772442787) (lf 15772442787)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 134702523662358) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192090799) (lf 8191246172719034187814) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 864785690750451723) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 8855464075059188760628) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 630578719991365640) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 118208171532435) (lf 15301640199) (lf 118208171532435) (lf 118208171532435)) (node (lf 169328347856932) (lf 9150620994035402981440) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410617757850) (lf 972878683709308936) (lf 120410617757850) (lf 120410617757850)) (lf 3326221)) (node (node (lf 6375596059) (lf 15435874328) (lf 6375596059) (lf 6375596059)) (node (lf 1499311) (lf 9150666042126304673878) (lf 1499311) (lf 1499311)) (node (lf 61029808365639) (lf 828759098391920660) (lf 61029808365639) (lf 61029808365639)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 12953329823) (lf 8412490002516081475612) (lf 12953329823) (lf 12953329823)) (node (lf 17248559265) (lf 9150639029324633423974) (lf 17248559265) (lf 17248559265)) (node (lf 1621361844068073572) (lf 828759098526138390) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 8855419034664868462636) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 134701180911652) (lf 1663051) (lf 1663051)) (lf 7584211025)) (node (node (lf 10805715081) (lf 12080021515) (lf 10805715081) (lf 10805715081)) (node (lf 1433771) (lf 131953610063926) (lf 1433771) (lf 1433771)) (node (lf 122610110882003) (lf 8191029983444245594120) (lf 122610110882003) (lf 122610110882003)) (lf 140753864851644)) (node (node (lf 10330573015638421438472) (lf 1080981567642140758) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1396180759362191382) (lf 1144039663100477540) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 140202699612375) (lf 7969660049559096819724) (lf 140202699612375) (lf 140202699612375)) (lf 3490073))) (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1144024266984898588) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1103489669972656136) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 7305658338692754096160) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 13422911512) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 8855256909476329340980) (lf 11745468587) (lf 11745468587)) (node (lf 15906414733) (lf 134703329247300) (lf 15906414733) (lf 15906414733)) (lf 2007267)) (node (node (lf 12013723795) (lf 1080963973643681803) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 9371981917422762115126) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 6272631650169745866760) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018049)) (node (node (lf 1286173) (lf 1117019160485757030) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 125358956118106) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 7305658327697637818380) (lf 7181475939) (lf 7181475939)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 9150638988642703196188) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 1103473178103300116) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574767) (lf 828755801064947750) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647215) (lf 10470088732) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 119858847760436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 1103503968992739416) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 98966516703364) (lf 117661167050838) (lf 98966516703364) (lf 98966516703364)) (node (lf 3691421747) (lf 139650862661696) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 828755799051681800) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 103914654638221) (lf 1026926274868150296) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548445) (lf 136355146301546) (lf 1548445) (lf 1548445)) (node (lf 1603336999258325028) (lf 828747003763834900) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 8855301941074556616748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 1103512760656707606) (lf 127008023109831) (lf 127008023109831)) (node (lf 140203907735759) (lf 891813892698193962) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600842271574581133446) (lf 11543830572) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707655931444491223180) (lf 9150620987438333214772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 5682263782215928414216) (lf 6107586627) (lf 6107586627)) (lf 16577781943)) (node (node (lf 963857191810515078) (lf 15436144742) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973740197) (lf 14362935382) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 1319071) (lf 17046683672) (lf 1319071) (lf 1319071)) (node (lf 2089119) (lf 8634112174264247173210) (lf 2089119) (lf 2089119)) (node (lf 131407143526567) (lf 999900282278887444) (lf 131407143526567) (lf 131407143526567)) (lf 3473729)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 8043591149838238384156) (lf 12953329809) (lf 12953329809)) (node (lf 141300197695665) (lf 9150666053121420951658) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 9150611975841031946284) (lf 12416589961) (lf 12416589961)) (node (lf 12175328519692063694858) (lf 1103490771497566246) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1657386792661942320)) (node (node (lf 1204243) (lf 1116991672963498036) (lf 1204243) (lf 1204243)) (node (lf 1958063) (lf 9371909859828724056118) (lf 1958063) (lf 1958063)) (node (lf 135804653084887) (lf 6125012661583527231496) (lf 135804653084887) (lf 135804653084887)) (lf 210015244697694)) (node (node (lf 10404368996933625331722) (lf 1080983764853276679) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12282388647) (lf 1144040762612105318) (lf 12282388647) (lf 12282388647)) (node (lf 9371950412022486253726) (lf 6272568601973985820684) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277083))) (node (node (node (lf 1597579) (lf 3293533) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 131951865233436) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1103500665089097736) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 891813892027105312) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246853) (lf 117656804573208) (lf 10537246853) (lf 10537246853)) (node (lf 11745452195) (lf 105565196386356) (lf 11745452195) (lf 11745452195)) (node (lf 129755929673868) (lf 134704671424600) (lf 129755929673868) (lf 129755929673868)) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 109964048818240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 981894682815184960) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 8191093033839028895752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116998273120780468) (lf 136354072559706) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15504023779) (lf 5682272796012252938260) (lf 15504023779) (lf 15504023779)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 6715425585324827770924) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 1103490770289606676) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291503) (lf 891813892429758502) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302673) (lf 1035913685531148316) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 131953475846196) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 5682227753418909384712) (lf 14966972615) (lf 14966972615)) (lf 8523800631)) (node (node (lf 30238650343447) (lf 131954818244720) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 8855419045659984740416) (lf 12148170915) (lf 12148170915)) (node (lf 6107521051) (lf 8781415865796572561416) (lf 6107521051) (lf 6107521051)) (lf 3260681)) (node (node (lf 846764701413228684) (lf 125357748158488) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058221) (lf 139654620758136) (lf 12685058221) (lf 12685058221)) (node (lf 1099008066820260004) (lf 828750302298767380) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391797))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 1035937877001551916) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 1103478676466827296) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411994799) (lf 8781541988576371720240) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 1026915282100977708) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 900825490804703286) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (lf 206716307161176)) (node (node (lf 18143619768341) (lf 16107233392) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 15705112682) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913288357382309134366) (lf 5534689831825006821388) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178773)) (node (node (lf 14966579355) (lf 1080989262411497496) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9150639022727563657306) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 6125039690877872898070) (lf 131407143297191) (lf 131407143297191)) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245323) (lf 8781623039076013375510) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 101166211170440) (lf 9372026947921477763116) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698504387) (lf 1103478677137915946) (lf 14698504387) (lf 14698504387)) (lf 1153054011731837104)) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (node (lf 35737416605713) (lf 9150566945342316298294) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609976631495) (lf 7305604282303086018568) (lf 122609976631495) (lf 122609976631495)) (lf 17114783967)) (node (node (lf 120407194837147) (lf 1080989262411497479) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577388695) (lf 1144046260170244208) (lf 16577388695) (lf 16577388695)) (node (lf 17248755873) (lf 7305604284502109274124) (lf 17248755873) (lf 17248755873)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 8855401011470265925660) (lf 55528894275619) (lf 55528894275619)) (node (lf 1459221259480481796) (lf 1103473177566429196) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941733) (lf 1071944679627030560) (lf 1941733) (lf 1941733))) (node (node (lf 139271) (lf 126453166161944) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 13423247412) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 134703328395332) (lf 5436465223) (lf 5436465223)) (lf 1728691)) (node (node (lf 10182728842672787832836) (lf 963875882433953856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607917) (lf 1144024269400817728) (lf 132504104607917) (lf 132504104607917)) (node (lf 189121973370904) (lf 828753600028393480) (lf 189121973370904) (lf 189121973370904)) (lf 3252619)) (node (node (lf 1946329101) (lf 10469212184) (lf 1946329101) (lf 1946329101)) (node (lf 1466539) (lf 131956697071716) (lf 1466539) (lf 1466539)) (node (lf 15772475619) (lf 6272568606372032331796) (lf 15772475619) (lf 15772475619)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1103469879702585366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361574202983892762670) (lf 999900283486847014) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 8486484157588052852788) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271052884099088) (lf 6272523563778688778248) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 17114800375)) (node (node (lf 84023517438318590189256710) (lf 14362001415) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 8855464081656258527296) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 8191147077034557440008) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 2214846491) (lf 139651399532568) (lf 2214846491) (lf 2214846491)) (node (lf 1581231) (lf 8486529212276024311894) (lf 1581231) (lf 1581231)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 119858310889516) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125705) (lf 134700912476192) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773452463) (lf 8781560015069509140550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 1053936880133685292) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 981894682144096310) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 6051207670890045292552) (lf 1761367) (lf 1761367)) (lf 1121531563521802424)) (node (node (lf 48930482233367) (lf 16643981323) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002839869819446395028) (lf 981902379933450326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587355) (lf 6124985642184786214924) (lf 17114587355) (lf 17114587355)) (lf 3326229)) (node (node (lf 1318945) (lf 1080992560946429976) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 9372063002007264231514) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071983720075411622) (lf 6125057705276382412822) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 900814493943431196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953526433) (lf 9150666049822886068324) (lf 12953526433) (lf 12953526433)) (node (lf 8121016421) (lf 7305658333195195957270) (lf 8121016421) (lf 8121016421))) (node (node (lf 13490004101) (lf 3473785) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 136350985551916) (lf 11208532105) (lf 11208532105)) (node (lf 972888033719779464) (lf 1103478676735262756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9372026984762097385646) (lf 8781623067663315697738) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 9731940489) (lf 9731940489)) (node (lf 1450159) (lf 125356540198966) (lf 1450159) (lf 1450159)) (node (lf 52232641470487) (lf 7305586267904576503816) (lf 52232641470487) (lf 52232641470487)) (lf 2007277)) (node (node (lf 48930482233353) (lf 1035945571099918422) (lf 48930482233353) (lf 48930482233353)) (node (lf 1396180759362289702) (lf 1035953272043389028) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 17114587343) (lf 7305577262904345001996) (lf 17114587343) (lf 17114587343)) (lf 3293463))) (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8486367050803601473564) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1103475376321282056) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458690218) (lf 828753601236353050) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9887652997286160605194) (lf 98965106622488) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884478223274941366282) (lf 8043600170231632674868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 134701986218032) (lf 15906463941) (lf 15906463941)) (lf 811059)) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 9371972910223507357750) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068439) (lf 7453205256490795139080) (lf 135804653068439) (lf 135804653068439)) (lf 2105599)) (node (node (lf 14698143899) (lf 1144039658134208523) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 131955757547606) (lf 12953526455) (lf 12953526455)) (node (lf 17181638816) (lf 7453223273088327909388) (lf 17181638816) (lf 17181638816)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 8486529180390187106332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543875) (lf 1103464382010146836) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 7453277329477995986980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385031) (lf 774704907143184412) (lf 385031) (lf 385031)) (node (lf 11068262641749675245580) (lf 1117002670831239220) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 134703731048522) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 98966516703378) (lf 1638535) (lf 98966516703378) (lf 98966516703378)) (node (lf 132504104607889) (lf 128655746220096) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043081) (lf 8191102041038283653128) (lf 136903762043081) (lf 136903762043081)) (lf 3449251)) (node (node (lf 103914386186381) (lf 12214255640) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581245) (lf 136354877866086) (lf 1581245) (lf 1581245)) (node (lf 8634112179769926238370) (lf 5903651739295679725588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 900825490133614636) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486189767) (lf 1103490770423824406) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735783) (lf 8781559997477323096102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 864785695783780396) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 9150611980239078457396) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 8190984947447971807240) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856916) (lf 8855491103254022799424) (lf 169328347856916) (lf 169328347856916)) (node (lf 999919527894007962) (lf 999900281473581064) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162383)) (node (node (lf 6375596055) (lf 15704342552) (lf 6375596055) (lf 6375596055)) (node (lf 1499295) (lf 8486529214475047567450) (lf 1499295) (lf 1499295)) (node (lf 61029808365607) (lf 891813891221798932) (lf 61029808365607) (lf 61029808365607)) (lf 3375425)))) (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (node (lf 106113677893777) (lf 8855211860285916020764) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 9150666050922397696102) (lf 106115557171377) (lf 106115557171377)) (node (lf 197919610028132) (lf 891813891356016662) (lf 197919610028132) (lf 197919610028132))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 9150566939844758159404) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 1103503965503078436) (lf 58829979639883) (lf 58829979639883)) (lf 7584210993)) (node (node (lf 11879456905) (lf 12080734260) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 8781325793804024987656) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 12416639143) (lf 1053968770064531558) (lf 12416639143) (lf 12416639143)) (node (lf 122610245099679) (lf 8191020978444014092300) (lf 122610245099679) (lf 122610245099679)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 119857237147676) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1103490769484300296) (lf 14161600707) (lf 14161600707)) (node (lf 16175177963) (lf 747685504442744864) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 1105944) (lf 10537279629) (lf 10537279629)) (node (lf 129204361732267) (lf 9150404814656219037748) (lf 129204361732267) (lf 129204361732267)) (node (lf 15839346884) (lf 134703463465030) (lf 15839346884) (lf 15839346884)) (lf 2007251)) (node (node (lf 14161207443) (lf 1080963975456096310) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 9150666024534118629430) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 6493992579054663139336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585)) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184565) (lf 126458467762266) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806307) (lf 8191102043237306908684) (lf 6778806307) (lf 6778806307)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 9150666010240467468316) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 1103478675661520916) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324327) (lf 828759099599880230) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 10469212171) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 125356405981236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 1103512765085892696) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 1237015) (lf 125357748445284) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 9150548936441364922432) (lf 3557187603) (lf 3557187603)) (node (lf 6376087635) (lf 7305676339897124077576) (lf 6376087635) (lf 6376087635)) (lf 3178761)) (node (node (lf 103914386137229) (lf 1080969471201902616) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 139653681234026) (lf 12953559221) (lf 12953559221)) (node (lf 125909316706469) (lf 7305604288900155785236) (lf 125909316706469) (lf 125909316706469)) (lf 3309873))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 9150449846254446313516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7896134315035445444742) (lf 1103469879971020826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735727) (lf 891813893100847152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 11543085067) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 9371981916323250487348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12470404365078690807826) (lf 5903624711100845686792) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16577650871)) (node (node (lf 963870385950048390) (lf 15435874315) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973740181) (lf 14631370842) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451415) (lf 8781541966586139164680) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 14966595743) (lf 1117012562409111576) (lf 14966595743) (lf 14966595743)) (node (lf 17114259631) (lf 8855473103149164445786) (lf 17114259631) (lf 17114259631)) (node (lf 127008828350631) (lf 1071957876316946452) (lf 127008828350631) (lf 127008828350631)) (lf 3506497)))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 8412526031313100505116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 9372063010803357253738) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098570) (lf 1071957876451164182) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8855473077860397006892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198019) (lf 1103492970520854566) (lf 13893198019) (lf 13893198019)) (lf 141303419363505)) (node (node (lf 1543675923) (lf 1144013269854748683) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8412697182392592056374) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 6272586614173472079880) (lf 122610110881943) (lf 122610110881943)) (lf 17249067247)) (node (node (lf 10404368998033136959498) (lf 1080983766665396314) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12282388631) (lf 1080992566852059242) (lf 12282388631) (lf 12282388631)) (node (lf 17248805081) (lf 6493929530858903093260) (lf 17248805081) (lf 17248805081)) (lf 3326235))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 136349911810076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1103512759717183496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 972878685319921696) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988677) (lf 125353386082328) (lf 11610988677) (lf 11610988677)) (node (lf 15772016811) (lf 8412580087702768582708) (lf 15772016811) (lf 15772016811)) (node (lf 15839297676) (lf 134705074077790) (lf 15839297676) (lf 15839297676)) (lf 2023603)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1026930679088971840) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 8781388844198808289288) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 18143888187405) (lf 1144046255204073483) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548459) (lf 139652607492186) (lf 1548459) (lf 1548459)) (node (lf 15772459235) (lf 5903633724897170210836) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 900818893063749676) (lf 12148056197) (lf 12148056197)) (node (lf 12027664488512300269574) (lf 134700107169812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361578709332567834702) (lf 909828290939273254) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1433745) (lf 1080949681536499740) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 136351522422836) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 5903588682303826657288) (lf 16040714439) (lf 16040714439)) (lf 7986798679)) (node (node (lf 47830836387863) (lf 136352864723064) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 9150566950839874437184) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 846763051944411276) (lf 126457259802648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 8412697199984778100822) (lf 12685058205) (lf 12685058205)) (node (lf 1099004218327990436) (lf 7305631310497920057364) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 1053952275511066668) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489704943750) (lf 134702523744288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485263) (lf 8781623053369664536624) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 105565330604086) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7969660047360073564168) (lf 14698569923) (lf 14698569923)) (lf 1153058410315284696)) (node (node (lf 13745439023113) (lf 16107044875) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 16107765872) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658223678075989245982) (lf 5682263784414951669772) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195157)) (node (node (lf 1302679) (lf 1117018059967332376) (lf 1302679) (lf 1302679)) (node (lf 21475369008) (lf 9371999951612480929882) (lf 21475369008) (lf 21475369008)) (node (lf 135805189808295) (lf 828750302432985110) (lf 135805189808295) (lf 135805189808295)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8043600157037493141532) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1103464381204840456) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 6125039693076896153626) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 7084369478396991160372) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772246211) (lf 134702523875376) (lf 15772246211) (lf 15772246211)) (lf 140753663541424)) (node (node (lf 1812127763) (lf 963870384875814966) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 8486529194683838267446) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 7453178234893030866952) (lf 122609976631447) (lf 122609976631447)) (lf 17114718431)) (node (node (lf 10537361555) (lf 1080989263955099748) (lf 10537361555) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 1144050658216755320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17181688024) (lf 6272613637970259607564) (lf 17181688024) (lf 17181688024)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 9150548916650155622428) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459221259480481796) (lf 1103475376589717516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 828753601907441700) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 131950455947288) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 963880283500363828) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 134703462613062) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450)) (node (node (lf 99516339626131) (lf 1026926274868150283) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 117660629778496) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549304248486510616) (lf 7231871349203642138632) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3260675)) (node (node (lf 10477894764999764770828) (lf 11543085080) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1466523) (lf 136354743648356) (lf 1466523) (lf 1466523)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363)) (lf 3375405))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 900819992575393836) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986883) (lf 1103472078725873686) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090855) (lf 1071957877524906022) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 810742494416699403) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8855419039062914973748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884099088) (lf 6493884492663606050824) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130791)) (node (node (lf 84023517546404981246148614) (lf 14362402902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466531) (lf 9150611986836148224064) (lf 1466531) (lf 1466531)) (node (lf 122060489244874) (lf 8781442887394336833544) (lf 122060489244874) (lf 122060489244874)) (lf 3244301)) (node (node (lf 2214846487) (lf 14362001432) (lf 2214846487) (lf 2214846487)) (node (lf 1581215) (lf 8855464093750886432854) (lf 1581215) (lf 1581215)) (node (lf 7449927751) (lf 7305658332095684329492) (lf 7449927751) (lf 7449927751)) (lf 3408183))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 125355869110316) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 1103500666699710496) (lf 119310502109321) (lf 119310502109321)) (node (lf 9372026984762366017742) (lf 999907975236288582) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288604689) (lf 1080958476085461003) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1026930678417883190) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721043) (lf 6124994647185017716744) (lf 52232775721043) (lf 52232775721043)) (lf 1153058410180837560)) (node (node (lf 48929945346057) (lf 16644137080) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 1053962172994764890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070879) (lf 6272559594774731063308) (lf 14967070879) (lf 14967070879)) (lf 3162391)) (node (node (lf 35736342749209) (lf 1117021358502264856) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559225) (lf 8855473108646722584676) (lf 12953559225) (lf 12953559225)) (node (lf 1108012517094375590) (lf 6272631657866327261206) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 10625612834976808763408) (lf 94568469331996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953460897) (lf 9372026978707803340900) (lf 12953460897) (lf 12953460897)) (node (lf 8121098343) (lf 747680006884605974) (lf 8121098343) (lf 8121098343))) (node (node (lf 13490069641) (lf 3506553) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 139649520484396) (lf 12416589991) (lf 12416589991)) (node (lf 118760746303624) (lf 134702523777060) (lf 118760746303624) (lf 118760746303624)) (node (lf 9372022478413690945710) (lf 1071975465952673872) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805715085) (lf 864790093830291508) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 7453160220494521352200) (lf 52232641372183) (lf 52232641372183)) (lf 2007229)) (node (node (lf 10330573015638421454868) (lf 1035945571368353878) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1396180759362289686) (lf 1080989268317175908) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 17114587295) (lf 7453151215494289850380) (lf 17114587295) (lf 17114587295)) (lf 3326231))) (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 13423050780) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1103478674856214536) (lf 14161584323) (lf 14161584323)) (node (lf 1071986469458493610) (lf 6125057710773940551712) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9887652997285959254020) (lf 100064618266648) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10994736874783114616842) (lf 8412535051706494795828) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13624713357) (lf 1103500667773452336) (lf 13624713357) (lf 13624713357)) (lf 1666396739890462770)) (node (node (lf 14161191059) (lf 1035927979182309430) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 8855473083357955145782) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804116066455) (lf 7969714090555602108424) (lf 135804116066455) (lf 135804116066455)) (lf 17249018097)) (node (node (lf 14698111123) (lf 1053968765970890854) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184567) (lf 136353804124246) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 8781388846397831544844) (lf 1859683) (lf 1859683)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 8855464061865049227292) (lf 11611185315) (lf 11611185315)) (node (lf 15369576645) (lf 1103469879568367636) (lf 15369576645) (lf 15369576645)) (node (lf 69826572574823) (lf 8781442902787499622436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 810733704162213916) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 1144024268595511348) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 134704670638160) (lf 6375989319) (lf 6375989319)) (lf 8523817079)) (node (node (lf 98966046916740) (lf 1638539) (lf 98966046916740) (lf 98966046916740)) (node (lf 8855301943827497320592) (lf 131954281152576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885001) (lf 8781397851398063046664) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 88521223348365) (lf 1026920777309929496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548469) (lf 139653412798566) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 6125012668180596998164) (lf 1876069) (lf 1876069)) (lf 3178801))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 105564659515436) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 134700241387542) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058063) (lf 999890383050244134) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 109962705862663) (lf 1695903) (lf 1695903)) (node (lf 6936768500368374268044) (lf 9371972909123995729972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 8781280757807751200776) (lf 5839151171) (lf 5839151171)) (lf 17114783927)) (node (node (lf 118209782210711) (lf 15301640203) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 9371999937318829768768) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 745501) (lf 1071957875511640072) (lf 745501) (lf 745501)) (lf 3211535)) (node (node (lf 10805829787) (lf 16107044888) (lf 10805829787) (lf 10805829787)) (node (lf 2089143) (lf 8855464095949909688410) (lf 2089143) (lf 2089143)) (node (lf 61029808136231) (lf 101165002522644) (lf 61029808136231) (lf 61029808136231)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 900818891990007836) (lf 10805813393) (lf 10805813393)) (node (lf 106115557105825) (lf 9372026979807314968678) (lf 106115557105825) (lf 106115557105825)) (node (lf 197920146980966) (lf 101165136740374) (lf 197920146980966) (lf 197920146980966))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 9371927868729675431980) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 1103512761596231716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129856716849)) (node (node (lf 11879587985) (lf 963869285364187188) (lf 11879587985) (lf 11879587985)) (node (lf 1433767) (lf 139650191573046) (lf 1433767) (lf 1433767)) (node (lf 119311441748119) (lf 5903651732698609958920) (lf 119311441748119) (lf 119311441748119)) (lf 1720444884563640414)) (node (node (lf 10404098780955983101962) (lf 1117010364661170262) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639127) (lf 1080990367828803686) (lf 12416639127) (lf 12416639127)) (node (lf 140202699612367) (lf 8781316788803793485836) (lf 140202699612367) (lf 140202699612367)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1103492968507588616) (lf 15235342531) (lf 15235342531)) (node (lf 15906726117) (lf 792721500716531744) (lf 15906726117) (lf 15906726117))) (node (node (lf 11611021453) (lf 196619) (lf 11611021453) (lf 11611021453)) (node (lf 11611234467) (lf 9371765743541136310324) (lf 11611234467) (lf 11611234467)) (node (lf 13557596300) (lf 134703731900490) (lf 13557596300) (lf 13557596300)) (lf 2007219)) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 9372026953419035902006) (lf 16174686383) (lf 16174686383)) (node (lf 9076770979996205891734) (lf 7305649318299359805448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952513)) (node (node (lf 18143888236557) (lf 1117021359777448042) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 128657491050586) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 8781442889593360089100) (lf 7181492323) (lf 7181492323)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 9372026939125384740892) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 134702523645972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 8781442903887011250214) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 10470121500) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 126455917625396) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 5460866824533992112136) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 30238247673875) (lf 125357748478052) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282405043) (lf 8412697187890150195264) (lf 12282405043) (lf 12282405043)) (node (lf 6376087627) (lf 7453250292487068925960) (lf 6376087627) (lf 6376087627)) (lf 3211529)) (node (node (lf 720662262378037388) (lf 1116998268757737496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559213) (lf 136355548954736) (lf 12953559213) (lf 12953559213)) (node (lf 130307497435301) (lf 6125039689778361270292) (lf 130307497435301) (lf 130307497435301)) (lf 3326257))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 13423181868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 1103472079396962336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485287) (lf 101166881570864) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 963864887317676076) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 9150666023434607001652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 6124985639985762959368) (lf 14698602707) (lf 14698602707)) (lf 9372063017957162926262)) (node (node (lf 963870386419851398) (lf 15704580202) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 99517816152213) (lf 15302459492) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451407) (lf 909801896888844296) (lf 69825364451407) (lf 69825364451407)) (lf 3326223)) (node (node (lf 10671579287) (lf 1035953265466703896) (lf 10671579287) (lf 10671579287)) (node (lf 17114259615) (lf 9371981937213971415130) (lf 17114259615) (lf 17114259615)) (node (lf 135805726941383) (lf 5903651740395191353366) (lf 135805726941383) (lf 135805726941383)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 9372063014101892137072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630363545429098538) (lf 891795194960723990) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 101166882275492) (lf 9371981911925203976236) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698537163) (lf 134701315129382) (lf 14698537163) (lf 14698537163)) (lf 140753663541484)) (node (node (lf 1812111379) (lf 864791188308672523) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 8486484158687564480566) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415303) (lf 6493947543058389352456) (lf 135804250415303) (lf 135804250415303)) (lf 140204310388959)) (node (node (lf 87421711769747) (lf 1117012563684425818) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282290327) (lf 1144042961635360874) (lf 12282290327) (lf 12282290327)) (node (lf 14967054497) (lf 6272586616372495335436) (lf 14967054497) (lf 14967054497)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (node (lf 1974509) (lf 999900283084193824) (lf 1974509) (lf 1974509))) (node (node (lf 11611119757) (lf 125353654517784) (lf 11611119757) (lf 11611119757)) (node (lf 15771984035) (lf 8486367063997741006900) (lf 15771984035) (lf 15771984035)) (node (lf 1695823) (lf 134706147819630) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 29139004465171) (lf 12885426187) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686381) (lf 1053952276853243968) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 6272640657369000624136) (lf 66526426882073) (lf 66526426882073)) (lf 3195139)) (node (node (lf 2214830101) (lf 1144050654123114616) (lf 2214830101) (lf 2214830101)) (node (lf 1548443) (lf 126459138850916) (lf 1548443) (lf 1548443)) (node (lf 15369789635) (lf 6051207677487115059220) (lf 15369789635) (lf 15369789635)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 98967589650476) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106338197510) (lf 1103512760522489876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 101166210482214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 1080949679992307723) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 139650057355316) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 6051162634893771505672) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 47832447000599) (lf 136352864755832) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499315) (lf 9371927879724791709760) (lf 1499315) (lf 1499315)) (node (lf 122610245066955) (lf 7453277314084833198088) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 846764701413179532) (lf 131954818023448) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 8855419057754612645974) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 7453205263087864905748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1144024268058640428) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125765) (lf 1103489671583268896) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773485231) (lf 1071965575314260038) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731785) (lf 1026915282369413164) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 9150449851752004452406) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 5682272789415183171592) (lf 14698569875) (lf 14698569875)) (lf 1153058410315284664)) (node (node (lf 48929945346069) (lf 16107266160) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 16644636792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 5903624713299868942348) (lf 14967070935) (lf 14967070935)) (lf 3227925)) (node (node (lf 14966579351) (lf 1144039658134208536) (lf 14966579351) (lf 14966579351)) (node (lf 21475368992) (lf 9150666044325327929434) (lf 21475368992) (lf 21475368992)) (node (lf 1108016365720846534) (lf 7305631311597431685142) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 8855256896282189807644) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 1103469878763061256) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 6272613645666841002010) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 1105931) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 900819993112264756) (lf 101166882259080) (lf 101166882259080)) (node (lf 15772377291) (lf 1103489672657010736) (lf 15772377291) (lf 15772377291)) (lf 140753663525040)) (node (node (lf 5570224147) (lf 981884783653765174) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446929) (lf 8634103147273783115830) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211661586583) (lf 8191047997842755108872) (lf 118211661586583) (lf 118211661586583)) (lf 1153061708850118878)) (node (node (lf 120407060603027) (lf 1080989262411497483) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 125358687682646) (lf 106115288719541) (lf 106115288719541)) (node (lf 14899937440) (lf 7305631306099873546252) (lf 14899937440) (lf 14899937440)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8412697168098940895260) (lf 55528894341157) (lf 55528894341157)) (node (lf 178127595151364) (lf 1103478675124649996) (lf 178127595151364) (lf 178127595151364)) (node (lf 1941677) (lf 828755800930730020) (lf 1941677) (lf 1941677))) (node (node (lf 385041) (lf 131950724382744) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 981894682009878580) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1103500669249847366) (lf 7449747535) (lf 7449747535)) (lf 2040053)) (node (node (lf 99516339626117) (lf 1035933476740448320) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 119859653066816) (lf 12953460881) (lf 12953460881)) (node (lf 189124053770264) (lf 7305658325498614562824) (lf 189124053770264) (lf 189124053770264)) (lf 3318163)) (node (node (lf 88521223397525) (lf 1026915279751708696) (lf 88521223397525) (lf 88521223397525)) (node (lf 1400987) (lf 139653278580836) (lf 1400987) (lf 1400987)) (node (lf 15504007331) (lf 7305586274501646270484) (lf 15504007331) (lf 15504007331)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 1103473178237517846) (lf 118210990497987) (lf 118210990497987)) (node (lf 140203907735787) (lf 7453376409769309945894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302663) (lf 819749693805658123) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 9150566944242804670516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271052884099088) (lf 7305541231908302716936) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130775)) (node (node (lf 84023517546408279848181766) (lf 14362435670) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466515) (lf 9371972915721065496640) (lf 1466515) (lf 1466515)) (node (lf 122060489244826) (lf 891813890416492552) (lf 122060489244826) (lf 122060489244826)) (lf 3260685)) (node (node (lf 6375612447) (lf 14630469656) (lf 6375612447) (lf 6375612447)) (node (lf 2089153) (lf 8855473100950141190230) (lf 2089153) (lf 2089153)) (node (lf 7449927719) (lf 8191102047635353419796) (lf 7449927719) (lf 7449927719)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 3408249) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303684) (lf 1103512761327796256) (lf 118760746303684) (lf 118760746303684)) (node (lf 9372026984762366017710) (lf 1071965570347958342) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436088337) (lf 1116987274648551468) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1035937877672640566) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 6272568599774962565128) (lf 52232775721031) (lf 52232775721031)) (lf 2105589)) (node (node (lf 18143619751945) (lf 17046757502) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 1080983770759037018) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038159) (lf 6493920523659648335884) (lf 14967038159) (lf 14967038159)) (lf 3211543)) (node (node (lf 35736342732825) (lf 1117024657037197336) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559217) (lf 9150621013826612281444) (lf 12953559217) (lf 12953559217)) (node (lf 1108016365720617126) (lf 6493992586751244533782) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p34006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a20b7c07102dd05c60388170811301bc04440b9812a02e20b6c07102d905ae038816a8ba31b042e845d98d8217622eac6c10ba9175e36085d686f31b0c1bc437f8d860dfa1bbc6c306ed1bde35f86f68df71afc37d46f98d7e1be2748c0971d2106a604b81a888e301d4238447380ea11ca236c07508d93f3636e8f069d931b0c7644ec588563b12759c0591d653a2e0398e8a9f971c943854fc98c761c2a7e3c18504053f1609081469f8707a479bc0711e6d3f060478117035a063a7dfc5c100753ef61658fbb8fae1f0e43787c29f731cb434f47b780e207a40b447b587a618fc17446f58a8a1b7c37a426b80d61edc13587b49b4336840d781ad1b0d36866d081b31bad3ede31f84ac9f6b00dc0a4447580ea11d2407c1ed0b251eae3f1880e8f1b222c3c6426b90f622343d287ab0f92090c135860306453ece0f480ea9f63108c2274b17962e2c643018b149f5b01ac135476b80de3eb2066c76b01993ebe34884da9f5b1504044432d865a03aa7d5c32f01d51de643387789f53165c2974fa78ffa1d327d2c7f10fde0fea7d1c78f0ffd3e8604a8f9f813612c27a3cf4701993c9617d8f2490172234405476580ce03343b2888b0e9a01f40038f269f3b0cf40754f4d819a3d340ad44a38136128a7cdc81109b13e66039830301d53e5e34784da9f1f3e3c2514f95807e028a7c9c4b900ce107c22b4f9180ce115a7c7c02d01d53e36084869e8edf1dbc0664f8b819a1d94445874d00f93e26033817902b53e1e3a888148e77019c39d4f858eca0332793cf2704d521ce44788730d4d01e603380789f071d443e54f8182f23d4607b808180ce020203cc04300f13cd60338f408f5f019c7a8883d0f5e09a400b80071e693d4603387550f0a3d427a3cf4704dd3cee3c087908e6f00740668f3b0e6d1eee41e87ba9eff0c1c3434f7d80e207dc28a816a8fef21ec3fb4f7b82423d9a403c7e3100d1d9e3b380cc9d53033475484d89ef3033426f8ea99d521d927bbc3070d2d3dd67b783fa9ee71d443ae42a381220a8a7b8c81b0fc61d8a3b0c7bb107a1d827aac09502120b747aa4f6f91021fa27b6c9e5027228c2440c88311011db63b680cc9ed7209c420889a9ed305cc1b24f119e220d8a7a2c1071e89224644988911e291d0e08287429e3b034c06c8f1c9ecf01c40fa838f02d13d96202810b04291ece44587b29ec721ec3d5475190f61d427b0c069019a3d340b04f5f884a12d27aec08d0586028a7a7c7b51e9e0c8a7adc0551da11d6e446875a9e433c841914f5580ba02e27a5c88d0f693d1e7a587aa9003084420b47a780d63d523a1c09500a602e239fc807019a1d0c3b747358f4e1ebc39a873f0e9a20147a347698ed2033239dc0cd0eca1da439a873b0e9a20047a3cf4700f93d6643d88009eaf1ebc41e88049eab08741354f53883e141c22d4f5180f200140ac4f4f911a1f227a4cf4901991e0643d87809e9b1e047a5c87b0ed13d263b58ecb02b11f3639f87cc9e8f002422b4f45812a071c78e477d91161df27a1c069008603dc0bc8f4180f23c7e0668f1f0e991e4e43387929e633cc43d34f3f83c2056279ec88b0f4d1e3e446878e8ffb222c3fe4f3b911a1d9a79cc79904053cde09081688f071e0c43387ac9e6b056403c8f338efa3cc6445874c9e5f1e6c3bac88d0ee93b0e04d8ec29e5b1cfc3d74f2b8422168a794c89510b7223c42d4f278f5e033439f876c9e4b08741344f2386423c8606687c71e3f222c3b24f1d80b602e278dc56b0b451f8626985928e931d243f04f19845a08bc35e474b8e96224278bc0ad09693c5636387129e271bcc1b28f1190fe1f4e44787d29e171b0c7854f0f8fd20fd23a5c74b10fa1bca786c3d50e153c2e1a783789e131afc39386f69e0f1afc39386f49e0b1b1c3794f03844e00ea780c6d30e251f6e3f287d591261f6a3a2c7d507ee1d143f44eff9122224c3e84efd86960d9277dc157070d21d643a86a68f1704c409786bc8e8f1d1c3c54ef98d7e1bd277bc2110b493bd63a287df070d20864498820868b220c3ea4331868a0cc40754ef3806a00dc2e24ef1815a083c0e94eef84660c3415c4eed82ae1422775c6ab1d413ba618f820107f50c2618482b89dcf18c424f84ac9dcb1c8437b4ee38da60e12770c3c30132089418582b89dbf148c28d81329d5712ec3488eaa9dbb026c266842b09453b6e36183ab079a0dda37ec7290df93b66003800105ee09ac19187a711161f1a76bc3c907853b561e7870a9da701d423786e908d93b46037810b01113b3e0048005000212ec281845502b63b364018ecb90ce1e0a764c3c706a20dda763c099078508a606e80e30075089e11382290d793b1603a84cd08d93b0e26784a29d83042c0f482149d7f1a5c34f83071d7b135c0754ebb824e13e275cc6b10d6e14b2755c0090002115475584da9d6f1cac37e4eb589721372759c10b00de11f40444835911620d2758c12102853abe2a386fc9d5b1364755c7fd1d53222c4084531860e1a12295c5310d6614aa753c6c304ae1762752c63f0d5a3a8e1eb870a9d430f443854849911e212274fc6ad0c7e1c2a74ec0b30e061c0410784b500c6075a74dc5f31d153a663888e9790fa3a5644988909d271b2c29b86f29d2304c40d44e8f8d9a1bca746c6f30d460d8a745c22b061209fa163c31d058d) (ReplayFast.packedGroup 6 0x43c63228710a1df1ca438550ed86160fc2875c6bf0e4e40b2874c62d0e15439e215846ea1cb212c42e50e38e4e1c2a870c6a50b95437e31a869ea1bb3be435885d2a0d7127c83550db86a20f0a86cc6ed0a65435e39790d586821a62869c7310b394346087859d03da3afa867c72d0e15433639685a4a1970d2c1c350c9879a1c2a1bdc34f06f5431e1e68378a18b1f8c3de50c3893e158a860c2b11dad42fe05784b0a17b16d431150bb893e157285cc49b0ab942de2dc803aa16b1c243818696a1671cbc1a08416a163111c25a50af8fea204a856c87f0de542ae3608fc89f3b3e741b250a98b7216dc01d4f9d8d461bca195c32b1f39429e1e4870aa14b06842af50a38cda19ac850d09d0b45427e3798f6f9ede0fda84ec20f041203aa84dc1fb0b45426618e82c8a12f1f141655095876e1c2a849c2b10c49424611282b8a11f024c04886198b561862846c06b100a3d64796876900263eb2845c095020e03aa844c42308ee11b27afcf5f0945421e3ad87fea10b107c841c45721033e9c03e455983ce083c2ac507f80d2141c4378ecd02c141f6022907b81f201f283cc5bb0c4541de7d3807aa0eb04a43db50738b1213bc2ae44b38c7e12ca2acc5591d2141c62dd8682a0df1a2c2ee8656a0db1af4113803b0b6e0982835c4ef0aee1572834c0f50096028a806c62f20190a9615e821b0549419e3a6807ca06f40dc7605065816e074a831c04300f9402e342900b0d053efe2e18fbea0c317a42f786bca043078c810505f860a0d1a82ec5810b39416e0f58214a0b310bc21686bca0af050c82ac3d506ed10567988fac881f1054207870aa0a719ac38f5051843201e47988268a09f1ac437b504d869e0dda825c47b011141262698474a08f12f4420504580e207d4075440d881a1c2a801c03f2005410e3ab90419036137a81fc1f702d11a5618383470c6e1a54385503d8c6218a281dc7db07e93ce63be8f38a07316d42e8503187e20f2c818503786661d0a7d9c0711f6540d62d485caa06704740c7503186ae0f0a817c3dd01d540b631b870aa05707e475e50298d0a1a0c813c5bb0c51409620d8454a04719840755021898e21ea80fc8450f6140762ed846ea03705ac01b846ca033080c80bc0a10eb61e6a80ac427089d404e7d6801b08ad401626b9004a0230e6c1ca86bca01f0bdc2ef868d0cad3af61898ebca01b16d4314500b8b7617f2804c62d0c51401e7c384d8a00b1c747fa50039d5601ea800c63b09613ffe1b187d30fce0fd239ec15b1d961cf2172c5630b250b8e17282e30e153ff600484549ff7141c0b04ff990823ce27fbc78f031d3fd618986849fe700d41304ff1827a092401d477982761de439e4fef8c5216d42e182609fdb108c23a4feb8e9a1e340c742eb85d608527f4c5971df13f9e38e85929fcb089c1304fe38ea201f27f0c4d5084611ba7a3c0f91e8d3f7e36186bf07653f7640e87d09fb7106c22b4fd98c623ee27ebc1f51e6d3f561898f4f89aa03aa175c3cb03a90b9e175870905cd0a9617a8f4f05493f4e7b188149fa3072c05c4fcf8c621c2a7dac71d06260fc27cac03502560de41304eeb888e18ec77585d0903f209c40f4f918ea202027c4c63305d93e160d5874288531fbc1fb44278852109c35e4f5383c6210279fc07b1e663cfa7a3c68f097e136a38ac3130e2a0fc27a1c7250dca160438f4f278faa1f42763c3751d5f01840a34eab8e9e224e3ad80a0911f05e479f488d8d221382445c381043a3c943d48f4b0551220e0138fb490f701ac793487980d63d1a39ac06d0e6921de0ee8f4290eb03ec26c4871897a137a437c4c31ea521ae0808eaa90d3025c763486783ba3e22431c4bb1f21217e0468f9490b31afc757407d80ce01f203fc06700fd01ee033807a831f023c0c7426980d609a2051c08d0145029e04680a6854b02441524191811e06420cac08f0329115e0368456813f023404f44918126124222ac06d08a9116e036845a88b301b422c426d80d609b2138c06b04e109be035826e82c301a40b0415b80d2056a0aec06902b9057e034815e82b301a40ac448f8126123a249c0930925028604680a0814b023405242a981220aa2153c091054d064e04781928deb1afc37a4857910621d2412c88310491f7e44187de9097220c42547bf911e1efa276c87b09d91ce643d873890a721ec429482d90f620b23d2c87b0f491dde43d87769083222c7c2473391161cca404c88b10c51fc644588088fdf1fc43f747d98fe21f623e2c7f10f89040e4208102904f2104413485590de217a426c86f10992076449881c8fc7224c42c45b18fc616c2422c7e310d5210e3f18856907f1f8c41f48318fc620c240dc7e310351fee3f187fa907b20f4434483b907a2152419c867107520be433882e8f3f219c3cf4771911a1dc23a0c88d0e811fd644687f48f4722343d146a790f21a9a40fc8770d4d207643886a68b6321142d84771908616c22b4c8330ad113b640f84ec8e83207427641038ee2040a00ec74100391cf639e801c8e731ce400e47338e660072792c06b1e493cfe08e80691e7d3f060ed8fc09ecb07ac7b24eef81323bba184c09906113b9635f8ee48dfb1afc37e4eb78d7e3ada2e9c6c10ba50dee361837a86fb1b0c1be4e9b80e63a6a13fc07304fd0ae604c82b888df01d4237416980e2)) (q (ReplayFast.packedGroup 6 0x123a687c1e122a923fe47f8911047e268266ad20d19aa06cc687520d836a06b4669401d803a201c22d50838036001c841520b808a01ec21d87f50e9d47de038806f23ed48263a687fd08a9421e84380a0874f1b841d3917aa40f18f4385520580f21d341338840a40701d403784869fff0d2c7ff52019fba0d8a8ffcf83064547f636d91fca0e317f483885fea3fb1c8477c51fb9ac605ec68151f7a3e647dc678807100de47e60b98d02a3ef01c48f9806f1a4547d6014801f02860f540a351f3a3e605e40bf8dbca3e7374c0ba8df4a3e309c43c181609c6f05e471b51ef80e601c43708357073947b678091eb87ea47a63f7889ca3cf007c015863b0c7e098287cc3d721f147962f08cf2a3c70c5414c51e180ea01cc33285fea3430f1c3854e33a34222b2706c07500e201bc7068d5f02f238ca8efc07300e20d3c1ce51dd80ea01cc8edc5b30bf93b9636d8ee4a3b31d4c4018455001201ea8ebc2f710f51cd639a8faca3ab1adc35d8234a3a707bc28c816aa3a308648e7c2ff1f59473626c8fe39fc620528e5c053020a02228e4c4b9091e10e43fb880ca38f135423750538e46414a8e2c6710b7617da8e1c0d701aa1c7434351c1817246fe1e5870aa37b15540ca476185ea1d828ddc1e1023a05828dcc06903ca1db28dbc107038202e28dac4f1236710cc35e51b185f609c2839c49720e546be36691ad87ce2c2a8d5c679214146a67af84b0a34f084c2d151a5959a28bc8d1c13913c1468646581391211467e038816b005e03aa8cec3c50e15466e33291998dc61c7a76ac7311da91be637083a90df1465e277855d21ce14ca8cac1eb223d464e30a8f290e1d46461d8917aa31f16cc2e8518d8e021264258518b8c8a45042d59189908e1f8c30a51878c8616bc30a444b87ae18fc05b82ec8887110c225803aa04f026c04c9026a30b392c72a86131cb9460e36e917a882b105403e518181ba036c04d80990d621b7436d862aa2ff026c04b8560a2fb1b7437b517b8e561bda8afc54322bd45e604d80950c6212c28bbc6350e1545d61a0869e8c5718a4315862d0d0945ce3208710a2e3197434c516f84ae174a8b6c6371f4145ae12982e69b930f3c04a8099067637228b4c34b02720d928b3c095012e0752486c3d1012a025c4865165898a196441e876c9b3b026c04b857b0ac1365e04c8d971b3a06bc0d98dd09b3b365c04a80991afa06b46ce490d8422074a467c8cf116204e44864efb8db23bea8b1c2e71201387e46d8567132d372631c82ec9b2f025404c80971b2e387c0da8dc8a10b00fc77ac4c12109388636691629b973bd444b4d99812a025c7108d99036a372a8b1c3870de61d2444450c98d86432288bc03f222e01ea786c6c31e19458604a809703a5457e36f86f8a2bb215c44b50f7879e43da119c65f0d3508c611882330d79456e35e82330785456604882f50ed9455e03582190e65455608e8f4ca2a7052c25151518126130c420514f8d9e1c428a6c10f229707ac0755147894a1c2a887c10f1ef707b40754b8991023a325c3c057011110be88681eb042a3dec887842f170e1b948884b8783d60ecc1a883d507e2036c070830f060a0c2c1e181bf033a0df412a824904ae00ec5c4869d170b1cb431b86988d3b1a745c38b850c122e3a5c3c6070c0a2e1a34ec69d17892e2637485bd0bf11a765c48603173110be1d9835107aa1b0c0f585810b2e16641f880db01c20c14185869d078606fc0ce837d0f6e0954124803b09e210bc29786e9228d2246448887ca28f2ddc8a2cb710c0e2dd2217c4f10a4210bc35e510fa21a0ecc1a881eb042a0f542a091470b020fc406d80e106160f0c0df819d06fa443c12a8249228a121a8a3c54103d6451c07483f122931c942ce5147a26e0f540f5913f223e036c1e181bf033a0df43db8255049214ac8a2c45f007544de03891369ef707ac38a8fb51ef6450e2a0859ca27b13bc8524f7b83d60c4c1f886e51f6a1c5488683b306a208541ea8869128a428c89f84d50cf244f41be8f7b027a06fc09f8f5b0a660f0c2788e8b00760a641578346a27b095c89e51418b56172a89ec1eb06260fc437283d50d861c543858fb50c6218fc34a913d227e134433c914107863b84745837d1eb60a628a0c3d50d8606fc0e0837d095e019480a513fa23e03ac04b83c2a27b01c4039807501c614cc34086b70bf944ee7b78e8ea21b1b7c8865077a0ee115289ccd8b02fa35ca887c29106fa443a89bc0750a551a8e0838d88871712ec840845887070e0c351838aa26b10141c086b506a244341d95133857a0a8a152c613054944c62aa848e8ec30afc04f8761054544be2f9827ea25b108c257512b8ebe0282819c1e1206544362a1910ca25312fc26c5127807e0282892cf73013d448e31d85d0a243013c09d511f81320c2c075511d8c62189288dc115023a35d288cc35f0075445e3a7875b10bd3d360348f4ca22b019401d511384360b0415151118e4a1c7a887c3b30dbe44363948ef8a21716f437586bca213035c06a871d0d050ce619c83cf0c7e441e05782eca20b13242ee8456a20707bc0948170a203144487fc4d308e5439e26690e6a1fb0d3c1ea837887471b841d186f8a1f70d143f450f9816e075a87bc333082d3ade1d88eb6a1eb093c1bb50f38e561c2a0a5c4ef0abd05160a580230289) (ReplayFast.packedGroup 6 0x129c22682b903a64cdc0159194a0db111c83685d10bb20f2c0d086b91dc148f639692b70d3e157c35986b7247a1bda98ad31502954d26087869ea68f1bac1ce53458dbe3be2836c447096a17443a186b9257a01d483653138b661bac989506d8d82111c25a85d10bb21adc358805d20d94d0e396848b267316ac99c534181ca0852430c5ab10c14cfe11f9303a6063a3a99cd33921893c461a58f110de54cf61a180eaa6771b1c37988890fde0fec18a869ea5230f2c0d0929090c307ec34b869f0c820c5443050c58b56450421b84b50d2e1a7c04e8641062a185486282cca673211c3f186150c821a5a99bc0ad028e075299ac727265943ee87d8368a667469c10583db01d54cc60fd83fa9f570d0c7d5532f8dd2119c294532d8dc20ea437b532b8db61c7a8c4c64123114ca62a38f0690c3218430a5327862a2e12992c5fb0512120a991c64125e14c8611f931f86960d8a949c3cb252546ce21891b2a63b1c9c34b531b878a43ca98cc5af0c9a185298bd1730d2d4ae60d2855ea523157c356870aa20f1344075433d89a21a5a19dc4970792026c19e9291034a068419d9106867b0cf4752c72f25710cf604d83c9261e126c157833d1d4a1cb49648e9f0abe4c560d28214a62709ec2fe48619f4a2182988c4d10d354c3e27b81a70abd4c3637485f6a6170d5c885530988fe0164243530789a21a1a982c42911394c0e1a58f10a20f0f2439692c9220e034410a51078656441c189869a86771cbc19d869ea20f0cac88380eaa4f31b9435e43cf879e49e22ffc5ff0de54c0607383f0a5ff0f3c87952fd806e009c0a3436786960d9a97dc44724214bbe01692eea1df1afc87752f98d6e17da97bc4f100754bd618a83fa9eeb3dd437952f38e5a1672978c6d30e214bbe07184a2a5db10cc25152eb8e4a4662974c19901d518063718600a5cf10cc21285d0a5cb1adc3588528a5c7111c8c752e183de04a40d452df8e8a3bf296ec5350b394b6696c8bc8a5b71b742fb52d98c8e2f0296bc34506d12e3e322864d171d4b56322864d17854b4e19b869a8bff17fc43f52d180760d7c967c4f30d794b36279816521b14b2e0808f78a1c71afc87152c98e5a168a963c30b214143ce35f90f29d4b06842af872d1d494b163218bc691232244379527986660bc25cad27917294b0e2a3859ca4334864747489990aa226438852c19d2e3a3a95fc44d04be175a95ec44709050cf606880af067a00ea95dc85710b94ae619d92a2a56f168c0f38214a56b079c07552b3889a12d219ec33d096a019417852b184a61762957c2530ba54ab60918148a5570c3434151cd81f647327f8c2551fe13e560908f94a55303ec26f515389a2454a80cc0f12031476607d91d8a39310748e4476181e61d827e3c0f71f8d4a9e25e8572871703ec1c5507f83ca41fa837c4c920dd3af604a8ebca4cb18cc9324f5d80923d728dec1e323794a9607a80a0a29b0c148a652a38c6e1a7a950c0f5200521c607f887090df01b44375271897249c294fc1f3249549860849260a46f011c91b529d83d205aa8e9c12923a544be188912e9f6b07e47da485f81de217a42cc72910b142f631790bca2bf1ca48af519b8e46466a777c61f1ddd4a6e02e8260a5330a4c5c252978bce1cd294ac1a10ac14a4e0d092918abe1aec1e1528f89ae0c34075528d89a614448445097847e0b2a847d08f047e425c43042c990c21f14164528b8a8e3be27e8c1071fa1420e841826ca5131ae42fe52878b6a18bc2e9528581f21cd2217c405085d4a0e268830d0c421a0239ad0830e6946c610e91b08b17162c0a5528180c2052293fc6d50d961b4460849df93be159c4dd527d8dda1bac238527ba4f22e4c3218b96a4f3191c3228b8ca4ef0f0c1678ee0a4eb1bb4291839c9723180c3048b908fc3146c3f04ebd80de041475e52738b7e00ea938c41d091d49be1f883c50785454e3109152861308ac184526d80a2172421d526b82523d9a934c6310b821274311521d87ae1cb490e5267869e051a33fc22304fd19f633e80e90cfd499615882e8a4c71a447bc526185a2497e02f80b8a4b312ec20d9258a4bb3ab4812525b902a136292cc04b01ea495e21c90afa15e136292ac08f023a078439b4ed59daa08528e7c5e7239d063e0ed818ea4a71d743d28242a4a31ab43548532a49f157c251474b8e961c3a80cc047203149360db8202a497156c0d4524983ba03f47a6524785461eec8ac524589f21af2921c1e52483141c0ad523f863a0fea91ec28d0ba548ee0e5870aa473156c2585237836a03c4050523582761ddc3c85019836a4062919c07500e61ba42fe523180de00a400f86c3028e306a917c571107e1e1a206c413081948b610c8268a45701d403886b70d6214ca914c647229d489e0bc8dd4a44b1aec35a8532a4471b2c3795221843a21ea889c2fb22251e9e17d87a6a43f1e8c3e4521d8c721c2a49dc17b03ba081a477c98912760c74477521b8052007c3618146a43321fc3e98efc843f088410f881ca42f200c7ac8ecb0ed200440ad4e6d8b66174a735c6b70d6214ba711c72f233917fe3e983688bf717fc35885fa9c3b077470e4d9f9cd60afc7364d9b9b36388c0d98d9e9b3706d40d68d9aa42b1b1c3875213893e188a908c63f016e12d2907c21923ad483631b8696a3c31b8c8f05155883e))) (q (q (ReplayFast.packedGroup 6 0x21fc43e885b1d2a186478a848b0ad615822c4d34f0796068489e91a30b1a16241f1802500564cdc89f510ba21646dc9a853e3879606849f1913c9fbb08fc1a58fdca5af0d2c96b53e38b1a43b29f0c24904aa00ea9efc6eb04f616f423085fca7bb3b840df8378a583297c9608f00a7b711942fe53d987e20c4c18785faa7af0d2c3698856a7ab119c23f53d38f7e1f9a9e8c4f122154f3e11f932106961b4c9b487d1103a15ac27190a4a79b3dc426c53cb8c6e4f2639186650d2d4f1e3f88758a78b070c25753c3827e09541be53c18c122c2a9dfc60913cd491e17a9246a77b040434782f91e413a363668e8ca7770d0c5c253b98e464ede31b91bea76b18245a3502d8e4640b29a5c64526954ece06688330ae148061a59200a74705cc284534f879600d49a751418b56225442487bf10b6450416693a30c294e9e36884e50ada4e9a9d8c3af1c154ebe11f834b09ca3f7636c8fdd263d3e3e04d8f8ea75b43ac56950b7847e42da9d5c34b0db2215a9d3c34b274d4ea61d6917aa74f45749c04ff380c23fca9d2c3b123053c1e36f85451e0d3e967d2870ea747027421b848b095d2c4636886d316214da67808eff263d2a8e36886d315454b5e11f9368913322642d58616a2b708fc96b82ca909f456c8d147c58f8a213a9d0c1a107960d4487681f903d6158425481d2a73f3b7425747898fa61e222c7c58f092e15827a7c0751e9d19b633683c2a73b0ebc7725399a3460f0c01a9398a737416423a5399807213e4118538b86a20eb49c5539783a2074c9cac05b028d3a6674c86f2a7273b742585391825a05b293cc4f124f14e3e12b85d4a71b13c435e538b9dc20dda7e6cbd11f9a2f0a9c4c05f03a94be65d88a7b167e191497c53878c8a4bc29c2c3a90df543b687683c2a7070c6c18b80cc9f4b3e9444e53818c8a1b4c387537f8542185a9bec66b0d2d4dbe374936ea6f7119c243537984ee17f29bbc5b30ba94dd6233930ca6e71bac9b753718c6a39b29b7c4670bf94db602c8298a6d709642ec53699f7a0d8a9b3c4470ba14d9676e8528a56718ec05992b2a6c70d2c3668384a6c301bc039829ca6bf00ac11a82b301d54d7604b803123454d6e0ce8ee0a6b3133c26892dca6af16bc3218616a6ab17f42fb82790d054d4e0f581d0a6a30f2c88c803b269f06748d1511986ba44629a6c31d07e94d0e18082b8a67704ec7978202a42b191490a533985061bda999c64d229d4cae375827b0b6617e28f5d1eb0e214c762b69214a63317f42fc930789aa11b297ccb0325eb0c749a552e38c764b8a977c6c10c7646fa96bd2d70f814b7e3a18482a5bb1c8499552c7863a425295dc1690a650cf621b833ca56f18e4853523d827207fc96f51c1851217ea8dbc6eb0b7e1af28d1c3c306160ae28c4c34b1e2545d62dc824b0ba5439637486bca1c309dc2df8234a18b193498c8f29229d42de1a2931ea16b1cbc8ba50ad89ca29e284ac23f1ffd41b697c8528844f18dc1134fd1907a201219ed0e106c5089e836872d044e4b2419e92ef0136128c7af8027020e3f448e091b701721abc96383c2a0db0cdc7dc4fcd8c9a1b3c3874b89868a2e22746c34b10e642b24b7c1070171221635486ab0bed21867bb9306844f18dc11347e38a0e3632336c2a10c310ede41d880486771c04961422781360cec24d8497261e089c1ef88850cda21841f583b720da1c8c04d896f126a1f8a4b7c72307ce25bc04d8945108e1a7c11b83151ffd25be04d891b0fc50ede113872307d62184442866d092e0cec04d83b712de1f8a1dbc723110a19041f3919b09163f3487183b70abe138c84a834b216e42d45db85af1d1942de53e8a7f0b563a3636b8e8ca12b122c52f90b516093f362458f6d1f9a42d45db9095177942d62d5823f0c2a439486250958b5e185442e888125ba3a3a7e6ca7d150a181453f4f6d961a2c143028b0690c3089c442866d092e026c391890910c13a3695d861492cb0d2c36b881c910b1c8c38f86b30d5242542af486187d61f8e07583430d3d089e987833b0fc6218436092b71c4628dc5108227146a1cb42ce92c90a6a07ec99d42279196125c24d809b1f9a211c39386c1263a1a7c7bb8f550d0e12d42d986dd089a00ec11182270bfa13bc84448618fc60cec245872d2522281c5188a11145e08fc99c47e3a61e0cec04d81ab247a1f8a423c5d90ba6113485b47e3892e0cec04d848b0e5a4b243f186bf21c6388c4b2884710c222148c48b4492cb438c0fd81ab12ca3a3485a91891eda4b7c9a65189847e462285ad1a325be4cb45824e8d83f626f409c92df265a297a4b2cad115ae2b342d5932d216a2a8432086151e524bc23f1c72d0b3a14d4964809b09161f8c4238861110a08fc9a1896f26662d12442d2c90e5a25949998b4090c34b2439688eb2666299a423d2c90e5a24249998ab28fc707ec4428e8d0fc64cec5e547e383f6218499d8bbd047e16ac8628847109e1f8c3f786150c824bd434d486190c229f2746cad110c22b32442cad7179a2a1c5df8bd3047e4314427884d0fb2221474651898b5643148c490b4a69b4cb4584534990a61da298ac4ef265d48f683686c11c461cb42ce92c926924c5491e85489eef3ddc34f534ba3d64bc27e6c7271f9a4c747bfcf7f0d3d4ade1e5930f092e0684949855f0d6e1aec77085d70616) (ReplayFast.packedGroup 6 0x2a1c18e82c88b1f1714357858f15471cb49db458f8b8a2a8c1ab83510b1e279486a83df2279464e2a085a4a27b2f2c56a8b0d179e2ecc5e985ab0da6191489e85510a9a464a89ec64527ae217444b86150a9e4e0286ac35706a241765428f6b95aa2c345e792c716913c3618e8ffe8b1f0d5c1a886bb1e1a2b545428bcb161a163c5e985ab279d3c367868ad50b1f2e9c5428bcb161a2ecc272858e974700840a3916695471ca435a8ba306be3dac55186af0e524edc1ab83511f9b2d145e48a8115a24b1c5844aa386be2a8c7b5c3bd27153c362bd90a4954716ac3578729276e0d5c1a886b506923c347b58b9115463f348568a8314f22a1c52f93ab0c8a225c9784fcd8b562e4455187291df2151c7e64aa395a62b245508ad715461914272915d25e13dae3948f6b1df2151c5374f6b8e523dac77c85471fd32aec7e6c5ab16d64ebc57c4f6ba3fa151c5b64f0d8e520f2c87786b50d760684852856309523fa40e94e878a824332646c7250b02450a5f8c72520b927962bb913c8b8b171488689e497d72a6411f8aee93cb2794398821117d616924f2c9e504612df621b847e846308c45e98b49150a2ecc4bc83cb17d62fc45e7872d0c6e4edc2d2859d1e1a083c2b58ad5113607045be4bf1950a2f2c2d5897907964d745bb8bf115aa1a9c58686ed0c062f145fac46727be4c249bc935097e32a145e58979269e0f2c9ae86c317de2c3437683a106f20ddc77093e1038646d422084ae97df1b4c5474beb8a822dda353c23f0da64c849b4834b0fb215343534ba38a863be25c8d2f917692dee1d7915e93cb0f2c9ae85810dca1c941f4914307ce27945bd4b7f841e06fc217837896f725e48518bcf23562e424f2c54322be1684107842e9047151c866470f8dc24ca22e2c5c51046279410893990e1e4b240fc859309ae1cc431b90d48e1f2f2c4f28bd316f64fb45d3856d07b22f3c4f48b0d0c8a055c3874b7ba7322eca387c6d11ed61c3a4f2cbcb07964d745e989e50e5a18dc786882516f6226a5bec23f26ba3b8464681f91d7d2dee39686371e1a02b45d386d1013a1cb41e58a8512f22b543de819903823afc96447bd847e0f0c15082cb0f7a3a5498b48258c6e1cb41e581a1104a00ac8d149e593ca2f4a5abcbf717b21b445468b55151f191474249e587962e9c5428b49179e1b4418e82c917664fb42b69141046e08fc56a837713d20e849f38b0c913718dc2588227104f133c7af48258796068494883c31de215e42be911e85930f2c0d083c305420c2c9ac857d04124a540e9848b013a0b2430c4823904a08441ec93992772208c5e68b7d17462c244f286d10ada13949f2482384224ee41e590eb0b562de45478b57174a2c2c4f386d10ada13940ab85091046209c439889b06963f3456986dd27512d5e57c8b6b13a21b4c2b684e502ae3dac9c04a8f84224ee45b64825879643ac87793f9151e20945e48bcd16e62d5c32393fb178120961e590ef27f243ac5bd8b7f168e2dd41e590eb174a13942b68a830e52151c4f393e716160e8c9d6823f10492dfe32283cb21d62d5c5988b6b14de1b442b69141046e08fc9fa8aba96af1ca42a392c327722d5c0f6859309ae1a447434b7b879643bc9fc90eb16f22f445a58a87063a2d5c32193fb178d2a3e1e590ef27f243ac5478b7b16fa2fc45f7864727f62faa5bdca8f079643bc9fc90eb17ea2dfc1e590eb17ea19145998b7b14e21b44742c31d23d539d698292f097eb2fbc326864527f62fb25f7c72925864ee40f6859309a6135c26784b70a8e2d5c7428e871d02040420f84d9091e2e0e405881296af1ca42a392c3277207b4107859301d2135c1a38e74951f0f2c87793f921d62fd45c18bf9151e2d5c18e87290a8e4b0c9dc81ed041e164c07484d7068e39d43218bef27f71b7494553f99fba0f8c1f29358a71708441e5938b272d4fde2b58f2aa5171ca494553f5875e0dda9dcc7290a8e16929d0c0d70b254e661ed83dd26b30f2c9ae81a123463bc401580eb092e15e494a4fdda69e0f2c0d093a121da08249cb45c58b8a3f749f6802d0d521b8c9dc92ed978a10ce3018bce805b25e41f58589269e0f2c9ae935915aa1b0c9cc802d27721af45e783e908664bb49f1c60317893f762c48bb28b8b16249a783cb26ba1afc36d9399005a1714037807527c625122e2c6bf0db60fa42e286bc8b1f16ac7ee44958e4a0f2c1f485a30b3a06fc84e854906fa4f8422084950b1d4fce851858501d602b48d45359974e2a145e583e70b563f7458645c583321afc2c483cb26ba10cc97693f10b8a00942279358a7e3151c8fe50a38e4a428c38f53ef838212c2976c199079616fc9a880b32356161484e92ed03ae018c2c751ab8e4a46ac38f53ed89ca2e9a219c4270866163a9f1c547090d4d662c79359094500b60cc86b309f200b4213843107d2163e39284af038202b42d1858501d516261e5935d0342468c1f583e900563bc42c780ea84630f2c0d084ef27c616248d183c30dda1b0c11853eb8ada22429d1c6e90d7a49ce2de9272904b1b44272871327d2225c3e887e5104a0da49d183f6a283191418e91410e1d4de62df9378a7d33a542b687128b1316249f14f158d8e0f2c0d083c305423c529f3c6d127cb055c7808f6b9ed6142299bc81b0f4122463638890a36f18dc85a4f158de6)) (q (ReplayFast.packedGroup 6 0x1c6435e458987b640ba164c3cb27ba0dda016c42d005a14d4118c7311ded00b62168535079600b41ab935d104a08c439686370b4a16741078209104e07048d1802b1d7d08c601682c9085a08c429a86ed07960d5c9ae860912e618145e18bf516e908c6216802d05921bb429a83e706ae4e1411842c98592162478a8bca859310b454082c88747134c24342c9885a00b41648a850a6a1be2164c02d085a16241f383a306ae0b221d1ca810745279629b89e68cdb2cf429b89c885932d245e789e5063a0b2433649e597a62b545a48bcf174e08fc368856d2281162621685350df200b21d1c53507462a1429a83a3179614d41d18b770a6a0f9c1d18357046214d4412858907ce0e8c3618357269e19b45e789e503f616942cf870103f2164c07184cf096212b4059844109f22df49f149e58c8a2d245d3831d0da215b47d2482586ae297c1f193588b1314d41f38bd307471ca41d1402d885a14d41e5802d0e5a18dc9db85a50b3a1abc10488250b1243b40e08827904e12c22c4c72d276e1abc4128209041e18dc1e583e90b0a3e3c9f78eec805b00b486a8589005a10b452b8a8113ca3f345b98b91157616ac57c86a716f12dce29a8a8113ca2dec52b8b7296f70f2c35d86b506be3db45d180751dba117c88c80b321592dce9a789e5172216ac5b9859f0ad62dec7ee4b7393ca0f2c10490ed02d207045b9856b16fe3f7657a8b0b15422c3c11f86c722812dfe2d58b7b8c122f443538ad296e716742958701272516262c490d500591626016842d14ae16245bd8b728b1310b40168a570b120d449a7853516fe167c0fc857f02d214d430286091786119c3748e6b26a9295e52b853507962a042c0913707d22d147b5c02f17452a065408a878c122e92540c537277d295e29a8bf114ae29e65b5853713a1295e1a883eb07964d749e187250b3a16942c2820f1dda06fc1bc837d052209242448487088201d49a8402d805a295c82e4a5f83f208242cf4a579fd210b40168f6b15021ca429a93450b563f7452b8a87150629e452f93a714f53f761e590ef1fba1ad49458a6e9fd31ca42168535268a3dac016842d0e5214d47f486b51df13fa684d8fcd079643bc9fc8fe91721426e39483cb21de4a2c9dc92c30d6a08249fc909a9ed73dac5428f6b27e229ba7b5c02d22163daa776d1a31dda0f0a885c42d0a6a47f2859c6e90bf1162629a858896f72cc45ba8af917de2de2016c351085a14d4016858916f608c25bfc58906a20f2c1048b7f21d942b622484ae8b130d441e585890b3e07e487681a12137164c07483f08b130d441e5820921da06840e083f101d2164c2ce8701235100b6216853517e210b41a885890a6a47f45d993ed179e180c01686e317893db6297903f0a513c6e36386cd165d2ba6302860915d13c3e0d085629ddb00ac88f4e8d841206fc8764bfb8d1e3de237cc7290df12e2606a80d307e12df61e5935d22152d5e0fc82090b452ae655c823f14d92d16392859d0b4a161484e4aa3884611c253fc5ab0c2923ae14e8b87052d226e36893e88cdb2d5c5fd458f8ada3bb2216c42d236e163a2e2c3ab2165163e216858f07b24f0439886cd1d1e21f474a83df0c122f449fb8712885b10b42c786af15460d441ab86091506171411f9303278117163048ad2885b1714216858f0cda1cb45e68b7d16891ef62338541090919b62e2842d0e5a163c336882511d61ef45c48a7b150e1b1c379887d1d2a4edc31b889b26661aa435580b314fe09ec9f485fd1e1e29e25c4c58f1d1a1cb431b889b013a3c6c11f869f062a0b345c487c09e37226c059872d276e1aac354858f15ae1b1c379863710fa3a549998acf04f64fa42fe8ac91e1f3b742338469089e12b2746c72d176a2df636386f311023c3c584c31525451ef6336882507964d745a58ab314ce24d4363860516861cb41e5863711361a5c7bb809d015a199c97487bc91d719b441285ab11d62c2453d8a8714ae297c960854d1d192c26584872d079618dc44d809d16fa2a8458786c727d61ef458081c123262be25bece8f10fe21f43e98e9526422b5c89d8f0103f63c6a584cacb267e2c0a475cab314ce4cfc57a4619860a0fc22e2c42d07ce163c33685c515a22a0499f8b088b8b162421683e70b1e19b41e5935d0b562df453d88eb14ae171430c4b7d8b1e0f2c9ae842d0b120fac33686f116fa08fc98193cb1ed92df63968909276e18dc35483e927e519b639686c3276d153e8cd86650a9d17162c086e52145153e2c28b8507d24cf2216c58f085a1714336854f17622f445e48a8315a61b1c9f585ab047e1bcc5d2860510fe2f0c5ba884908ce15045be85ca8cdb10b42c7854f235e2a0c569823f1e2246b230cd0ad1d1a0f9c52f454f8c12163a216c58f0b8a10b224ad3e106ed10b678a934f07964d7424a86c30796153c3048bd112e61b1c379887d07423a541bb933327c22f0c98585bd0dd609ec21685fc8a9f0f2c3048bb117a22c2c747887f10fa216c74a93331e022f0c2a7856d0c322e9415083c303324f642338b74892b1c941f384950b024ed43048b0b213644ea24ac3e707d64d3c1e5935d0de218248d78bb116162e944b98e8f09ca21fc43e885b1042279c0ab85090ad6153c24a866c9ddb139477650d58c122a0a2e2c58f0b8a3c563048bc88b8b162478a8b4b17a2) (q (ReplayFast.packedGroup 6 0x52ae30389f2a95314d4868949e88671b0436191a5293e10ca8b3c1350e0e1b0c8b388cea5db4bb45de54a7a92e1aac35486ad08ce17dc2fe852f0a520c440fb84d7293203aca52c087090d528e37f87051eed527e360949f2943181c3048bb6a93f1b04a4ecbbb293718145e154998d5e1c1c43454978d521ab403880750a5d10ce35f84330d7e2f127cfc7051f3d257e35f8ba70a6a1b045cf895f12ba18245d290d18dfe1c148685495a7821a5a868cfb921a24332a0cc04f2831524e2dd8624a9231b0c8d0548f863a390aa46c5111d8910c621885570945522e33785bb0dc617e2a44c66f0bed521e129863d0ba54e869d0803aa783135c9e054858c6a1a5aa41c3b3052d520626b84cf20f151fe255923aa8fb019c034806d1a0951ee0f081db19f151e638481d2948b1824522533b822a077499d54778c8a185aa3ac4d723f551ce25f80c2a8e318ec2ec546f8246049c2af504d87424132a36c70703a151ae17b94698bc2513a7abcf570f4d50b63749379286e00ea94bc4c9252d39ee077807c9ccb0e94a164e5f9cf6397c2ee8e649cf717842ef8e7a9b9b37346c24dc79b8e35ea6e6cdd5035e37326e3cdc7035e373aa33c9a3120208fc489525380920b0c9298f5ca3f70c4c3414e11a3f606140bc8e10a8cb04740ad4f8387a2074a6b2c5551ac935ae6b585551ad10c867c18320a8c7178439a5461883e130422b545f807e01ea6d9c1f702dd33ae6d9817919d5442631b8631221151760b98d809e47024417a82bd1e45516e17a8324a8b31fec3b1545781fe080a952c1292549515602a8146a8a713342158474a8a3177c8e887b110861832a27d08d08ae513600a944b803621eaa24c63521ad505e3179416a88f01a40358388a88b1c2434f47398f021ce42738d26a88715ec2af5441824205b2a1fc1f502dd47fe07c91ff00f9413e1d78257287a0ddc3848703209e174aa1ec6b50d721bdc38085d2a8770f1c1be543984ae16cc1bb87090ba550de2de84690bf945768ae8712a86b15c40c8878f106d43ce31890f2a86716ec2fc542b879a50aaa18c3cd04ae50aaa17c4a10ab950b613d8296873f0e7c785542b873e41329b2cec326c94a1603284249b4b0a841608da49e4f1b4c7934f9785ee4a126e5c6d31b963c02062c40f0429030e0808f96803b032c06280c3003950a60e181a89f17019c7c5542782020c8c26d881b0f9d50960208117035a03dc9a8c19126a201eaa11c1e50a02349aa10c4c72049507e25d850320495076260841f08a9506e094929e881707840ad4401881610043854ffb83ca3feaa0cc41b08714aae31092aaa82f16d431251e38cbe1892788c6cd23c63c42a0ac2610531504e3a9807aa8231fdc21d540f8b76424a38dc6b30e3642928f1c237053113a608a84e90a1138de8f183f49c27384c71b8d64a81b038c070861b0d01502e320874aa8131bb41d091dea80f05cc1fb53678b6a18bc9b3540580e601c4a01c6b90d620e728abc0432399419e021915720cd500625d91cca57b01d403792bca7ff1bac8ef53fd80ea01cc2fd50938c66424a9fcce231f69476625d91d8a7eb05cc9fa44b3816e12ca2e2c3cd0b893cae3988f2aa57f18fc95f4ebd83f23af2932c3c924c93d760798f5ca7db1c849f64dc3878e370a9fbc12125394816035920484d70bdc1355165812645927a4c0691e91485e0349216a7eb077469353f3808a01ea83bc17923b23b2c4338019000a41da687c08f1a1d4fbe02b8f02a2df1c948b753ed8db60c4c38f53eb80aa022287ac3d321e94fa613c85f8a7cf18d49e453e58ba245d422153dd87a61c2a9ebc35506f14f3e2c385a2a79718fc85353c382723c4a9e0c307221d45be2bd85a29eff3dfc34b4de98b6645ba6b1cde91ac605d470853b781ca039c34153b58c6a1b0472253af812e026c2b153ad82ca39aa9d5c1650a5e44f429653a782ca0e729d0cf15205d4c36235866726194e66197866917094e4e35986b502654e3631a844d26d54e2e197866317094e1604b809901b2036c818535d8dd609ec98c508581de42129a8c78f0e9d4d3e2f886bca68b0f4410881d68b4315ac2d0533d8dd617f298bc1d703a6048c75752f980c6051a93fc6ed2719297e93f8a5ea5d33e3c34d52cf83d643b2961c577029547e68f98d2323f233c2722c3cb219d390637492ce9b4b369472282bf1c81109604d8424a5831c0c34c4b7b833e2dea957c301060e1892952c1ef02d54a4603285d09bb3012c9524dc386a20de2684c1ef025205a2212c425007533d66848dd919ea05e46e14df982b600444204d27822a056a684cd271a1205fc6fc4d2782e605d469351b5873a46b60fa816a8e8b1d141b151ab81a64e828d4c167073945061898686a27b134c2374197832e07440f48132a2171b4c86550d98a0e343a793d31f1e4e432a0cdc19b0abd43563758f150d7942b6020807aa1370e7482ec12d0d7940be37692ce9fd3174c35c83769fbb174c35c85b70b720df47e6c13d00753e961a9835500753c561ac8f149f1f035406b86869e2b0d6c01d4e998d8e3a623a5c6c70e9519b63368b489ddb1bb4279835b0d792fd605b84b097c3059c86c4b918fbe225a5bfc125024e1af25bec5b50c664aba5bdc4f70abd2dce2c181670a65297e3648be094af18cc15883d7016e25ce12982ee904b) (ReplayFast.packedGroup 6 0x7f49d2946704c2263c2838d3291e302642fe801d01b60364470c097114522fe00e80db01b2026c04c80970ac61acc35b86bb0bfa228e13d926e891f007404d8097091e1a4c2b186b30d6e17dc8b6917928e91a4e00e80dd01b2164c45186930a82255a349c48712ad123e00e809b0132025c2478d151a9e33fc6a88555117d123e34980d9005e123c0b4809b071e358245fc0d9005e05a406e80db0136025c375838f072e17ec99e900b0d6e15947848996891f151420f84c10bb603640178097091e115c4028f2d02d20e041cb91b11a2615546a2448f883e130424746938bb6151404d809719ee342c6838555098e107c247c48f0d262032451c0dd01b244342c9486d9016123a3b0c9431366036c067802100620d1c480826128ce0c7469646939eb2115a00ec8b7003a3b944d7809b0132352c6b086930c26359a349c01d0136358404b8d191dca1c748bf8d65132d07f604c8097078e436a00ec5450d260f7c3b086bf116e1b8c38685db00da03640678095005e026404b886d003a0ea40fe8283050e0b9c0b488a30e3a4b6c35b86b9109e0f2c10a88e11a2a35246a9947b05f222fa470c21b1a2234d4696947b05fa22fe34691649147005c04b88a304363444699886f19f5228e04c80971a2a33fc6a8886f90de3e8c8de486d83fa0a1c079c09501e633740808ce281e703cc07a8d5883fb1b8c451401d8ec2107c260806d01b202540178099012e07f468a8cdb117e007438e85fb1aa60a0c6958287009205a46a48cff05f2495200ec0990ec207f404b8d15117e025466d841f09821b8c2ed806d01b200bc8cd8d5110da0a0c695804902d233fc08e8507003a4952436c86d0bf922fe2ed8381071a0e3c2fd8cff0e3a047483f8d5083fb1d8420f84c123fa14d445b86e30bb607f4451c5fb0bfa1994436c6b901b6033c01080990062025c1d78ed7068e50520fec06d01b202540178099012e0e34141828702d20b9c0fe8d1719ba34b468080490582047492a88a311c2055c00e41fd812a07f415f82bd19ad07f606c802f02d2033c45188e511c223dc923842d03fa054c10a8cf88ec347f429a88b701b2033c04d8095013233846a7886d117e0a0c69893a5050e012410d82c105ce355c45188e511ee1d840ff842d042a349245fc0990136353c04b8d1d0bb6022c6a085fb05f6087438e90211ae121b604d809519c203d46b74693916e176c2a2809b012a022c04c8097134626bc2d588bf0c821c7433289b311e234746708d4f0c2a35c442d81e3098e21b44918d4105f6087443d80f301ea1a4a491c09b012a026414182871b4a458a478c8b7135e22fc38e917f132e176c04a84c1083e115c3ff88050eb63cb447887a7124615546728d4505060a1c6998f5d1ab5248e04a80971a26334c14182871a223d7468b48f18136026404b8d151aa2155449148bf812a02642fd8283050e0b9c48088bf11e2184c496ccdb1a560b0c6a448f199ce35741618d34917f026c04a809919c236946a748b78dc616eca4445458a8a22dc6af892d117e1b8c38e88f0917f24b44a793af01ba03642c986e9012a026445f86b906a217f414182871a5e0b9ca3348bf985a026404b86bd078616ec38488bf135d253e06d80d90132025c35986b70d7623c42fe871d071a49ba496c0971a36026c6b549238ac2265a478c0991a9a026c6b48d6d0bee184c2dd89ae917f02646a6809b1ad2184c6b680dd01b645b481448b78dba536436e80991a9a02541d788bf050e0a0c45b8d5505ce34bc15e88a2917f176c04b80991a9a00840188d3f0bfa1e9c35c87a91e9622fc6978ed704c122fe04c8d4d012a444c66f48b781b200bc1d481691a0a02646a68095050e0a0c6aa82e71a5e0af44708157221a23c22a2c54529ba45b48c080db01b200bc01888bf129e0ec41d488b702d209fc4918d051a7e055c2ef94df130522fe8c080db01b200bc018860312a60ec41d48169117e09fc4968d051a7e055c2ef898b29bf35b438a86f4a9bb268c301916d1365536e31b84b09ad715846b58996a3033b948c094d98e521bda8c0c0dd01b600c48c086e10d0e09fca6bcd6d0bbe34fa2a2c9ad0a8a1bf42a291fd01b603641d883a907e115164a880d9005e151445d816b130e34140ab89270752357a423c63b108d535687384b0a9a70f241688305078607c407554d1892e15e42ae434d8132026c8064137869a04dc1b254cf893212b23e2c2cd0f8a172a7fac4d11fe9533635f8bcea997042c5c354c98dfe1c1434f54c78c0a27e2a62cf3302b92b8e5748ae10c0e2b8aa61c11503ca056aa60c4051f6952be07d80f9194952b67cc85f884db08641365143a95a52bc10786ff228603aaa5fc219297b0bdc7d654bb9eba310aa5cc4bb09b152ce3fe87f2a92f12f48e6528581ea421e843941c9f3f03ec9f9495f844a4a12294c6ff0e0a1a5c7bb94970d521ab475f80eb09aa14a2219c95f086652cc29a94970dfe1c142ce8f770b4a52e42bf858321163e7aa5cd4970dfe1c142ce8f770b4a1a7c2bf910ea96f01647d854b581ce1bfc3828ebea96752cc35f8b76a9671b04a58cb6f294f18245ba44338a6a257ca4b94a722ce52a421994a38d821afc9764433a94614d4a538432a95f1aa435681ed03d214b2219d1670a6a525c37f90d1086652b484e91438afe450aa56c6ff0b49))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c4b983468aa7026404b83571dad0d260799313003903ce00e80f3069216cca43855301b6033c1a393710502228a2a9c5b3069a037406d80d90132025c1ef926f0d6a0d049aa4349803a1b0406780db0baa03cc2a983470c6a39140fe8349006209fc06c8095005e008404b83f10f720a340a08215106e24fc46988bb19aa07fc6764837812a026404b8907117e17846a68d2f106e33ca45fc0950132025c69b8d2919de20de1608cd511891ee600e80f30692036c018827f1dca26b469d85e11abd154e00e80f30692026404b83ff07be154c1e145d5803a026404b85d48693026404b83490bab521c35c8ed686930a3c14980db019e0d241a386350ba61adc31a86c101b6036472283f11dca20da1a4c099012e0ffc1e186b911ed03ce00e834d01ba036c06c8099012e23c407985d507be49bc8a086bb06921ad4a249191136624c44d789b7135a48a436b85af218a22544398551117d175634981fd01b6036406780210132025c1f887b90e4247f477288c305220224384847d07861ae42ea47b981b600c413f8095013224c44898901135a1b5c1a59483046e0a4498f87d10faa0e142f08d9f1b6112366cd8dcc81e7007434988f111ca036c018827f069a036404d808b005e026404b816901e61ee447c88fb091a35546ab8d491a2e34e468084c105f608740f0887a891b51f400e834d0b8e026c0458099012e0c5c15f831d091a34546a78cff0c160784260934891f7026c04a808b0132025c66d8ce119be334c66e8cd919a2087426081e123ad1ee604a88fb0f72241e66f85e119b123ee6aa85e11a711ee6a3e80dd01b6026c0458099012e12342ee85e11a6e35046898cfd1a8e0afc17a84c103c21a043448f20891b51f404d8099012e35a46a68d1b1a7e341417d821d057e078408e88fb0546491c3dc848d0f260652472c0db006223c413f801d012a02640fe892307be2464483893f06961b5c349829911ca08dc1b187d10faa0e142f08d4d19be0afc6aa492391e2036c06c8099012e0fc493785538aa61ad48c889ac91e300741a686c101ba036c06c8099012e16cc47888a30d26249c49183f124de1ad49aa86351c45248e1ef894311ca3b9414189229147036c06c8099012e476c45186e324dd249e2d9834d01ba026404b82850516174c9b8870907861ad4a1e935507be250a478c01d0b66036c06c83f307e21b8c2fe88f1050a23de31d85d291e3007406d80d907e60fc42d986e30bee1994349871503fa23dc31d88f09247025404c892d1246335c15e8cdc92470afc1608d2c91ef025404c8931122626cc480831d1a9233741608ffe8aa7036c00e834d01ba1a1c018827f29ae17842a948f18b661b742fe93391cd9238631d8e6c9187033c01088c291b70a2c2fe48c38522022486e847d0bb120de9d78e1e8d27025404c916a8a8b393c2f08e72803b036c018801d0a8a1a4c4d188e1135a09fc30188f1136602540108099006207f441b82610c720f24176483783fa244c461802f00420a5ca418405078a458446d8141027220da478c693134623844d686031366036c018827f051e0cdc14981fd28ce39242f08e3c91c31a4c06d80d9012a026404b88e124de228c0fe828b05120a14173890128ce38fc72182bf1b45238606780db0132025c47088f10512228c1ef8ed7068d23c647089b311e2228c1ef8021013200c404b81fd1dae0984a4148f1812a0264145828505ce24040fe83df28ce523c4a148e18e4619942fd8289254522fe9d7899691471ad4944486d82ae36da41bc095012e365c6e38dcd0bc21e9c30788430f611a4e067809b012a008434991fd011211f42574761857a35fa397cd790b92360a349c0d90d26036c04b80990d6a49ba349c0db01b21a4a32dc729265918ae39790c88a8b026c04a835710d21c24258401d803a026404b81fd07b20d5c4348ed70e060074996916d0ec1007600e854501b60364315865b0aa617844d68693a3220fc22a9c0db01ba036404c80970d261a1c2a986b924dd1a4e06d803104fe026c6a08099091e351c2ee89a70c62189a32dc0db006209fc04d80990e1a1a4c41b8d371a82123c6a384c1083e177417e865a906f1c3406c809b005e02642f089ad124e1c8441b84fb02e222ec0ab8cff1a0e343417d84c1083e184c32dc65b1fa2441241bc5e110d91a4e34985e1135a1c8441b886d930e1bd44a848378bc2249c06c809b005e026427d81711176055c67f8d070982107c7ab84568d27036c018827f01b200bc349816919f91a4e06d803104fe1c34349871d1a891a4e04b8d1303c2026c6a0841f0982141c2aa857510da20da315c0db006209fc06c802f0c561b6c37289ad02e2263c2f085dd19fa351c28387171a8918ae35a80db01b2026404b926e8aa7037406d809b013218aa247cd370c26351a00ec0db01b2026404b801d091e1ad4375926e891f007406d80d90132025c2a988f1091e17dc35c88a2891f00742a988f1117e1a4c247814d0a8a037406d80d90136008404c8031205247ec31988e10d760e4c29988f727b1238606d80d901322382478c0dd01b641c22a9c8bf0d26123c0a6801d0a8a036c06c8099012e23c435b86b90a6649bc99a809b012e265c4c785071ae2154c68f48f1917e1a4c247814d003a151406c8021006217f447886bb072614cc9ec8dc911ef) (ReplayFast.packedGroup 6 0x35d483a8d769a530c3c61b8035025e34a435e902f0dd209fa694c035061e17ac668827e9a4b1ff46688e9b1d1636142ed84589a4712f47bc4d1f83f21c7431082e49a3b05ec9244d1b9b020a0c6bc4d1992ca35e268bc0190036056c3c18fac9a2b056c00b8fac9a27205440887811bf134462f090829a1b01bc08680ea8803030406484bb097212f425f8d851b0e36346c7809b28a64f042008d7e9a173cc41374d0781820324351810f097612e425e84bf1afe36146c38d8d1b1e1004a294d01884e44521c8cd81072235ca67fc1f702d533ee10c82f70976040426b84d11b1a361c0498cfb1aee077c2f091d699f7024c25d806d19f620147ac8f2d0ed209a40f281e3070235cc83a8d7499f7107c67bc5e108ad33ce08586a3199e33ae0218ce299cf010c77a4ce5897e363a3f1d02b0fc5338e07d807c99ab335422b4ce1803a042c0378ce3083e361c6728ce109a2339c2f08d7b0622452a673c10b00de12ec22c84ff20563632671cce319cb363c0618cde99c7042c25d8ce108ae11542f084fb0a0613fc6bd8d731b1a0c440f484d7233d33867ac88150976336c66fcd7f19bb0a4c6c04cdb82023eba66cc2bd0645335e1c88d8099ab0edc3064cd3899e10c2668c38d1b012e8e0489220936f006c8e749b38ab63b724d7c0bd0fc126b634685df05ee01ac10b80130036001c10e8d7d06160ae415d83bf064635d43e58f590ea2441403e8d85199e26b46c684cb03c6260a4d6c07509a607e488f8d89021612fc9de81db1aed269e25f8d8893471a342ef8983131f0244047898b9afa0efc6ba498385ee01ac43d876d1e42085c10e883d057635f432b83b5077e18441dd91a291e3177c20a88f092cb0a446c047e19b12030c6c2868d0bbe03240ec82f70fc235d40f081e31ae63634291816f070209bc4b287b08fc3177c06483bf1afa1e9c82087b0882b000c00984148803176c0f684d300ea17cc6bd82f7003a1f840758d890216333c4c38d870802260a4c3c09309721d92200c10b0b2e1004244498389a607b403a801d0fc203ac0858ccf0be635ec17b8c37291a3b14291851b1ae644e483087af226a36023f0c5f31af6176c1868d7d0f4e1ec440d888d1b1110062f485ef186e12940f683130e3a10041f883570d7a155c3f0497d88f20222404c657203e3eb2061c5dd0976202422b8f590185202625d88090187205406148098036002434782f9020225f419182bb0bba12ec3a88f6300fa3eb46678d7b050a35e415e8d7d0612184483788091022030a4bec4bb12ca1f3a4b9cd7f05f2040494b8d7b12e625de1418d8092e735fc25d81011af2010c03e875712cb206c061495786261c74455914092a712ec6c447b783b2254c6bb87b7025205bc6ba81e31b1a101421785811711254e0ed8d091ae925463458d88929f3ea42994943a3763cec819451786ee3c2c03081428a1b145c28686bc8a43146c2908f18927f19fc14f49339c6a348c0be8df4926305f40c181851b6924b649682c1057a3652496cd91057e37fa493c0fb1fc63ad2491c17902bd246620d9104922712ec26f49078b0a414a480c51902ea318a47dc0ef222d23e675a86131026202c24848f780c60522478c2ff0ec900ce01982ee91cb07843cf820291a703ec26f88cf9f0e01ea464c8c90bbe178466148c99932177464948c79ee2136a462c65d2865230e7a69217117f006422a48bb83e23b5a455c6b90c3e49ba451cf6907ed22860318fc4906f391410a46db8d9a480200ed16d0db600723dcc27b05391b6e04d809520011a4e04d80992011176631d8de8803b00744bb860912d100ce0108031006517569828f0080670cdc130401d803a0374019897d221a11b49fd8474891f18fc751448d807e3e9c73d401d83fa0072079c6b50d7217da00ec01d01e625f21d4d0290c4d03ce24683a901e6123c06c802f02d2036c0678021012e050410a83f10db6175494588aa8bab01dc2ea817502fe37ba2eacceb1b890ea624783a88a8b13944b2448f805e0f2c5d143a9891a036406782150751123606d80d90132025c1d391910d6a1b6c93743a9919e0ea48fe80db01b21be475b83f08753008401781410136025404b848f091a36841d4854711550ea62a283a90a8e24ca1d4c0db012a00c40ff8d771ba603bc01f83a91dea176c2f0827f1b9d123e010802f0282231c24780f381e64cb2247c8a101b200bc0b488c9091e0d2c1b287d10faa026c2ea85d901ee05e41c18dc11b7e0bec26087348bb3026c04a8dd51aee42146eb45d58dae0e141c385e1244d151606c802f074e0ec40b491f2891f02646cb8dd11b7605e445040f38e060d2200ec0f30cb600721a4c35710d1007600e848f0d2624042ea89430f720d244d6801d069a26bc24780f301ba026404b835707ce45041e189b70e1219342ec8545063a26ca3dcc5d512860074247869312020d244d6834d135e037406d809501321ee434089b30c860c747348daf1aba0b041428e468f730074247834d069203cc31a85d981ba026404b835707ce450496083c28bab0f64079448f81e60f642ec801d01e617541a489ad069a26bc06e809b01320a0414783e7228226dc72f864d091e17846b645d9803a03cc2ea87b90c6a17623dcc5d501b6033c1a3863d04a617662ec844712ad175606d80cf012a026499693350e02)) (q (ReplayFast.packedGroup 6 0x6c60d8842b225906c6269803d1aee44f423684fb0a4635cc0d88d7b0be6363c00e82cf1b12099e25f8266859f01e417982f9059d099e0ee8069017e1a2c68984de836306c46c484d3007a35dc03c801d04ce0bcc17b82cf9a1a35fa133d13d0bb6134c23684fb0a4635cc0ee80bf1746343c4c541b19b12134c236851b227a01bc61b84bf0972363c6c39061013640ac041911880f3362403c84bd1a9901e66c480bf03b2099c0f58d770362333c0fa81f103f235cc88d8d8d1a6e01e46c5850102b61e1c418853a80f306c46678cdd1b0a11ec6c480bf04ce34e403c8d7b03b2039c0698b87011235e40138059043211b46c1887b05fe363c44782ce9a6f34e46c480bf19ba361403c8d7b03b2034c0bd945d1b1611ec5c382931af2483c6bf4cd988da23960138088881705ec6c541b183d635dc6c480bf03ea07c46a48d731aea02043a981b111c902fe07d80ff017d099e2ed8cdd1b0a01e46bd8267199e102c23c8d830bbe363c69c8cdd1b0a362403c8d7b00d6076416794531d52223e66e8d85085601e46bd82fb1afa07c40fc9152859f362403c8d7b00d607640728d87083a136440a881310221fdc405884124da124417d82f71af218446be8d7f044a0b3c15c440b99ba3614073846f21ce44b2133c5db19ba36140ec80e704ce102c23790e70846361c6c180931a6d099e03c8d7b04ce35246a5888e8817353c6c58cd90815353e66e8d8503b211dc6c180451a723e2a69bc0451f15337669b8cdd0a0e35360fc8d8c99bb36240f58d7701fe12ec03c8d7b00d607640f88d75011e353466e87691eb2116266ec0791af60bdc6bf8d8903d635dc25d80ff20ee33726a6c0790bc235ea66eccdd199d352e79980809a9307ac0fa8d7702f235ca205c1f91b1a02043a6877d03ea07c46b98d750a02446c2054d39811e07c46ba48f185fe23c203cc07903d635da03cc93b00f205e469bc1f51ae525de07e80f9017f35dc01e8cce80f336041458d370efa25dc0ec81f503e234e46b9911b1b0a02fc0ad8d8f00f244ba69cc1d903ea07c40fc8d73223649046c64d378e9a34dc49d47e385f21f8a69bc72f19f703e4040497792ee35e43978051199e010c1c080f900f61d343be888f83d607d40f88d77111e35ca670c787100e116266ccd8b227206140f48d76935f141c22c40bf83d635dc05f896582f224ee0288cce8e5f248c6bf40bf80a207e46c684cb03e235d404781d901ce333c07b80bf0e5d223e4478d7492470a1c6c047e38d1a0c92397d0d90fc6361205fc0e701a6039406f8ccf017e0bf417c8d7d1afe08ac8ca81f503e207e46bb8d731aea446c6c68179050235e4021807b1e7e1d343aa83810efa20ec13f88672486176c27d85011b0a362c844872f12a218323f1c08f1a1e3cd427d8501008a362c8448d82873301d400e80eb223e0c3c1828d7d1af635fc048821d073203e44d791d6845b12dc9548d8880f308ac6be82231af200c401580790be608b43f18d8480f308ac6be82231af213ec01c803100561d846c285070a0636346c5902b00f221de2cb81108ec3135423a45f1821e3eca2b9c4b9083a1242286c289018635fa01ec03d00a30a2c6c0403d821635ec2f880511b163acc2868d8508f615cc7688b871afa009c01e8d790e5e08743b0450d9af617840288d8b1d66360c20d85971b1a131c22b88051e5a1e9c6be85f11b020a4414981eb1af214346bf40519b1221dc2f8801d021601bc6708d8509aa15cc6be914b0be235ec1838d7f02021a444b2821d05f6360c6bc872f00a20af466c921f04851d868e385db0f4e1ea43d18d8104860a4c3b045f18be221de7598d8b00b2042c04484791b1233846c245f19af6363c43b89650be121de3468cde8be335e43979450876f0edc307457389aa042c03791948a1b0c3404c810b00de362467d80ea873300742f085df1b0a3f546c740138022004c8f8422f8d1e4b2a116c5f31b0a03b406b80d301aa033c1168ccf1a1a36246bf869105ea0af419187cf1036244a116c0ed008601f43a68755045a1f346bf82f5057a0c8c3488d88845b362411684bb097e36142f98d8e845b043c6bb8d8901da034c3be87fd0086176c0488c37045a36141c5886319c613ec00c87530f3e08bc06382fd1b1e17ac2f883991ae605e428381591b1a0e047da83f3040d0e661cb8171072704ac82e422f80ce21dc4208d7303b635d41cb9102845b36240218ce30bb61d343ab8f3d103608b46bd85f31b1e1a2c954422d84360bec7d6415f9e6201f203cc10d199e010c0878d771b1203b406a81dd02f234dc6bd8079097212ec69c8d871b0a09fca29838109f601ec799892280f303b40868ccf1b12043c6bb8d371af605e40ee804301ae035461b80791b0a08b413f838100f61d343be815f07260e6427d939a80f3043c6bb810d199e05e40ee809100ce362407690770a0e01e46c6874d0eae210440d82fd1b1e401434484de845b03b40868ccf1b12043c6bb8d371af608b4117803902f2077406b8c3708ea143427d85211b1601e46c6874d0ea61df441a879f02be15cc49d83810e1a0fcc5c44d39986e12e425d84bd1b0e36146c6852128a534de048817905f6414443b8381097a12fc6c08d8d1b1e34d62018fb49a6705e4698c1691ae534be25e81df0ae534b617a91329a5707940f181df1ae6) (ReplayFast.packedGroup 6 0xcc46c782e51aee17c46bf87e1005e00a403c89b701d60b946bb86a30662363c2f88d7f0d1e12fc07684931af604a46ba808f098a260a172c3311b1e269c17244c58662363c24985df1af50b960948d7503b6124c6bd83311b1e177c2498d7b00d604a46ba808f05f600bc0148079136e03ac076876d107a03343c982e51b0e0cc46c78113006e06542a584a30c22254432b42e58662363c017802900f226dc07580ed092635ec0948d7505f613141728d850bce1c646bb81db289d1c66076861f807a4a5c66742e585ca1c341988d8f098a00bc0148079136e03ac07684931af601ac0948d75025a04ac17d8037186e187c23a85db0dc61af42dd895122ca19640ed88651aee3d8c2f88fad135a35fa30fc2e50e1a0cc46c784c5005e00a403c89b701d603b42498d7b00d604a46ba808f02560bec27d8edf1b1a078c2aa80cd106615d2172c3311b1e1314017802900f226dc07580ed092635ec03581291aea023c09582fb0226187c6c282e51dbe35846c642e58662363c262848b005e00a403c89b701d603b42498d7b025235d409682fb022635941728d8c8c3f0cc46c784931af6179c6b4433180f2124c6bd8129025a04ac17d8c370e3235ac30883310d7a187c455888b1af90cc638c89b71ade1a143448c3700f204a4095812d1ad635b46c3802f005203ac0768d7505f6044c1cd8d5f07e20fcc1988d7f064a1f243c791bd1b1a14943ca4d6f986e01e4094812b025a35ac6b68d870bb641846b48d849adb18743108d5f0d7935ae38c802f005201e44db80eb01da124c6bd812d025604a417d8037186e450434185db20c21a246c28d691b0e493c31b93f91b120e0425d84db1fa609ba6b4c02f005201e44db80eb01da124c6bd81291aea0bec260944f03b635dc01e8735199d3596035808f1ac3078c6b24719805e00a403c89b701d603b42498d7b00d604a46ba808f025a04ac17d8113006e30dc38c871d0d7a36340f18d611b0e130c6b2c0cd0f2646f26b0c61d249d357e38c839b24dd26de6a789b70f6e36024dbc4b7092635ec03581291aea023c17d80cd0eda1da43c98f2d1eb2357c6c78d61099a36142f389b7096e115a6b0c1291aea023c17d84b7092635ec03580cd0f26357c6c787691eb2044c6c391bd1b1a134c6c285e7083e115a6afc11309ae134468f4d5d894618441544d5b92a636126abc4bd1b11335ea25845a8927335c2494d5389921434673cccf0bba1cea249c12d025600d461b827f092636142abc5ed0bea1af2249cc37025a04ac01a827f0bd6363c0948d7505f611442498051199e353c2ab81e31b1a133c6c38d8919ce25ca6a7c0bf1b11155e61b85eb00a2333c6c784c90bb6023c39d4493986e04b4095803504fe17ac6c78493199e14346c44493805e00a403c80eb01da30dc096812b006a09fc2f58d8f0992176c0948d75011e0bec39d802f005201e407581e303b636346bb86a3221e25ca17dc035186e0bcc17d8d4f1b1e355c13f84931ae604ac09685ea892700bc179802900f2124c6a78d8f006a0bec6ab827f0ce203ac32e85db1aa6361406580c70226155c4b28d5b199e35740ab817908b236046bb880705061d5c6798d789abb490c0ad8d8d0a06362c2cb89230221356e01e828b0512021c6bb8d7f1b12517434889d692cb3fec0ac81611b1a140c6c5859712ca35da2abc2f300f2124c6a78d8f006a0bec6ab827f0ce219bc2ed8d531b0a032c3c3880708ae26bc22c841f1b1a13ec6c385930aae156c8614d5799a20bea673cd8504fe0a042ed91c11af2339c6674d5389260bec61b8d531b0e35546a78d8e9aab00dc01a912f0be618741ad8d549a9f353c17d4d5385f633446a94d55a05e1d826a9c48b09260bec179803504fe44bc6a8c63120f1124e17d84931b1e353e17c872e9a3f363467bd1bd1b0d21be68f816089270bec1798113006a124c26a84d709a236146c68d8710de09fc1c08cf71ae6141c7fd8d1f9d9a507267bc03505f60bcc437839704fd21be24984d51b0a13446c3841f09ae363417d80cb022600dc0118029005e30dc2ed84570ffe1e3c88c91bd0bd604c46ba47ab86861a02249c02f05e600a417d8037004600d461b91190f56124c2f5c5eb269d1eae01b82fb05e6044c01a8079025a13dc09884f31ae6128c6ba8d870926176c2f98d8510de3f9c6c6449384fe0f9c34342fb85e600dc0118029005e01e46bd82f705f635fc6be8d8919ee34346679119077e0ed424992771af2010c06591cc892735ec17d8d7d077e00dc01780290046446467b82ff1b1e00d403c8c370c3e124c6c6879509e64b4429281328f2b1c7468f84f70b25124e6bd82fb1afa0bfc6c786211b0e18441df8d750196044c2aa91bd0f2a1eac2494cf79af60bfc6c784d11b0e13546c2841f09ae363417d8d7d0196044c1df8d75237a1e447ac8cf68f6f0e3c3db4d4d8eae206c43a4d4983be348a116c5df05fe3eb43d8881b045934e605f888c9a6f135403c8307003a3432689c2f7007a35dc07e84d503ba01ac23d8d0f0bb611bc87391010832108c6c38d8d1b0645443f9926c9a1f0bdc07e81dd04323eb43d487ad1e5a1fd44198d0f1b1a12f48dc8ba3012635f46c386211d8a3b7427d854b0ae1343e26a8511251a11b46c1841924d9337607b818500f5223e6be8091057a3c82167d21708a9))) (q (q (ReplayFast.packedGroup 6 0x188425146599f1e188467b43fd805e00a40758037004600d48e18fb512ae0ff488c92d10f2a0f0a262c4310702102c1378d8f031a004c6c28037004600a40178079096e131c26080eb1b1a361c38e91c30c42124e88c926e8863004c6c289531afe25dc1378d8f05ca35cc0f0808f0026361417d8113005200bc7b085070a0636346c5902b200a470c31685950d3d102e262826f9a9e004c6c284c9018235ec2f382e51ae60784047806905f61db43b78f2d100e09bc2058d7f0926473c667801b000e116c0ab8f4088170b946b980c11af636040098d850992078417d808f00d21db479685e7051a47446bc426f8026361426482e51ae6078417d808f018235ec2f388788183353c13782e51ae6078404780131b0a0bec0608d8f1b020a2c67340c1811e0b946b981e105f601a4060826f019a3b2c0098d85022600d4188827f07022592137c0131ab506c638e91aa82bb165c6bb40c1802636144a98d4f0bb60b946b981e1011e004c6c282fb1b020a2c39d8cce80270b946b98069018230dc0ae80131af606c46ba81e105f6023c6a7876d107a1d9c3c785f31b1e17d42f685db022600dc0118029005e00d403c895122324b442ab84f7032a196432b85f10c223b7438685931a3d06c609781310aad004e0d88ccf02ba176c00982e51ae609bc05e81e102a635d41df8d7d0f4e3cf41ccc74d010109be17d815d0bb603040d88ccf1b1202fc5d18d7d077e35d40478764836301440ae80c105ca35cc01e8d7703ba362405f85db186e360414982911afe35e490789a3011e363c6ba85ef0bd21e2a060c26f018101460288d7a8183030466784b7005200bc03c81b101d60c4c1cc41b1810e06c46c484bd1b1909be0608ccf007a35dc0ae85db05ca35cc205817b28ba362c149828b0522269c6bf8d7b1af236246878d8e818312dc0ae82e51ae600dc0118029005e00d403c8c37018205e44d38d771b1e17bc2f4831301d64b4468340c184de03040404399934e363a137c077019212dc009838105ca35cc08980290e9a1df479e815b09f6362425c84bf097a10046c38d8f1b1a10c46bd826f1b0234d4088426f82ba176c01480790f4e447c6be415d82ba3622133d02b0731057601b815d08ea0b946b98029005e09bc6c6851104ce333c89c8785019207746bb914d10ca35fa478c0bf09b5219666780bf01021e4e34890428f0b00dc0ae847504de363428882e504ce333c89c80bf09f635cc08982719a96056a133c03702ba11d423784fb05ca35cc17d8113007a102c6bb81dd04ce056c6c787871a6e206c69c8d7e84df02fc01b815d08de0b946b9856b03ca12f41378ccf007a11ec2cf426f806e057423a84fb05ca35cc17d811304de056c4328f4c84df00dc0ae846f08ea13cc00982e51ae60bec89c817908ee36046bb8d83008a3e2c89a8091026605861df8d7c82bb004c1c082e51ae60bec0898037004600d407480d7096e134c26684d504fe36346c38d891b1e35ec0f28093017e36040ae8f4d02c211c4044842f199e05e46bb41619ae6102c4788cce82bb362405f82e51ae601a425b84d31b1a079417d84cd1b0e024c420874d002600dc27d81570a0211c46c5847708f6360c9f98cce8027004c2698d8d05ca35cc25b81e51b1202fc17d84cd1b0e024c034876f103613546c7868b09bd004e6c4803702c211bc2ed846d05ca35cc17d80bf002636342888d8b1156333c137815d227235fc3c28ecb0f263cb43a98d7b00f6001c13848ab807a06c40bd8d7684df00dc0b0846d0026363428882e502ba3b2c89c87531115004e05f803702c211bc2ed846d09e613ec1728d7305f6044c61b81e5097a3d8404780131aea35ec097855682c30b940b08ecb0ea622ac667826f1af61e4c6bf888b227211dc83e8d82911725dc040443185ca00d461b84bf097a363c6c6912f1aaa0d6c4d9843102651e4e0178079186e222c1818f99134e1e4c6c4426f9156333c0b08ecb0ea61e1479682fb0fc209bc6bf80c1111522ae0b087871036362469c8d7f111634dc672426f85f609bc03e47e1a0f609be003826882c30b946b9803700f230dc0b080bd019207940ee81e11b1a35dc6ba803d025e04c466787e11af6057423a826f20c21a8c1ccc3991b1d05761728d73022613ec288913902b909be4458d7f05f600dc61b84750bb641841378d8f0f621a3c82047e1817a0c3c3f0416185ca35cc17d8113006e00a4017816102b213ec2058475199e176c89c8179211235dc6c08d831b12453402280bf080235fc45586911af63e2c2f9838d170a24aa455c41510f1102e01e847b081635da445c30505ca35cc17d8113005200bc03c80eb1a1a03b40878ccf1aee05e40ee81591e922196765800328251f86017802900f203ac1728d73022600dc61b81e503ba07846c68d771aea00f42ac812f199e155c23a84fb0a2244e4a6280808f57248c6bd47938972363c6c385f31aaa1eaa38cc10f1aee05e43d745f189a613346c685551b0d0cc613f8475070213ec8dd42e585ca0cc4262c3131b1d0cc61728331060a35fa198c2e506620c3c6bd449392ee179c9078d188663269c198897713450cc617280e901aa04a46ba82fb005200bc05e80c903c6076c6c68d77205600f41878d8f199e35ec19892971b090cc603c839885cb00a40178079092635ec4db80eb01da) (ReplayFast.packedGroup 6 0x177c4b64391843a35f41168d8500ea01e488f83911ec63624152822d1b0a02fc0608d7b12ee13542668d8f1b0e1a3c04983b508e2176c4c143b5807a333c03380bf12ee0a940608d7b05ee08b46c284cd1b0e024c3b3878f09a636348a887c71b1213546c7868f064a0fcc074821d1afa01e41da870d07e20e041df82691aea005c2f88194876b13ec05f80c11af60bdc4bb803d199e019c152822d1b0a13346c380930ede20fc6c484d3254e363210ecd89054a08b46c280bf018235ec17b803d199e25dc0338091043a2e8c8ac87690bb61eec3a883311b06108c1c890e7238e361c6c7861305510e4601e8ccf017e03046bd8d890ea20cc46c1822d1b0a11dc0ae4331808a338a152cd891aae36341168d8500ea12fc25c8d8f1b0e026c81542238702004c03c81531a610556009807909f60554111422d845a3622136ce6b246508b605f80c11af60bdc01e8ccf12ee12eca31422382d635ca061c9731b09030606180e90181030e0618d8882e309b46c040c380e602fc18a803d199e01e400e80eb02e20a946c280c31b1e088c26b84d104fe36346c3838107fa0e44283886f283a0014403875719c505c601e8ccf017e004c03c83b51b0a17cc26984cd08d6363c6c68d8704f605c41168330876b176c25b803d199e02fc0618d8f09a2361c7c98f59102a336a136c7b7045b07946b940bf9afe1eac05f801d00f2177c2f08d8f1b0a05861838f4e817f00f466780bf00e201cc03a8d731a9e35ec6c2822d1b020a346bc8219008601f43a687fd1e7a05847d68d8f019634d44d78d8c845b02fc01e8ccf00e635ec6a78381045a35e41468d80845b09b40afc04302bd02fe3d580bf1b1e007403c822d060a03aa116c2ff007a333c25b8d4f0e6a361426984cd1b1236346c3868b130e08b40f1821d131502fe00e803d199e01e41838d8901d602fc25b84d509a236146c38f93100a201c79687571dea010c6bc82811af61e9c2908d7d0cea0ed41df83bb24ed148601e8ccf002601e46888081070234cc1f884071aed14362158eb51b0d014617c8768807b337c6c48051007a35cc262c0131ece3602249c2f70976178466d88151eb23d8c809403d85ee25dc01e8d7703ba124c6c284bb28d1124e01e8d7703ba25dc2498d8b08f613146c089a30522363c6898d78898b12e425e8d87291a3632249c98f007a35dc0ee82f700d61a444bb801d00de348c6c688ab010e124c25f902b1b1d124e17b806b24c5116e25d8fda8447363c26b8d8d042e01b405f84b7044608ac6bc8d7d057a491c1fe8d2a854b35fc348897709aa13346c78d8708b6088c1158d79054a35f222dc4cd1b0e134c6c684d51b1e09fc1fe833112750ff60f283908663019c04982f9096e08ba17dc92308b6134c0398079186e35fc1fe84750a4614846b9913911161d343be830f066235d404b82fb01d50ff62118d83008a10ac1fe8d8688b74a342888d8328a601146c389231afe0ff6348892685f70bec6bf8d810e9a1ecc06a82831af20e3413f8e8b042e34b46be42fb9a36010c172c0ed00f90636009807909f6140c6b9839702e1058679e87fd239e006c882415d85ee25dc00980790ea23d8c04087e122720e040b441318b6a175a060c07900e6007418780ea8027004c6c289531a9e03040988d7b002636141728d7305f605746bb81dd04dd05760098d85026235ec017802902ba363c1fe8d8d278235fc01e8ccf0bc23e5a0aec0131b0a04c46bd85e71a9e03041728d7305f606340ee861f1aed03066a780131b0a0b946b985031b160ff46c6815d026235ec0098d850bc204c46bd80c11aea0bec5d1816082630c3c09844318b2e44e2098c3fd1b1a03046ba8131005200bc03c84311b1e135c075871d1a52069c8d544319b1210c466780131b0a248c4b94431802614346c2415d83ba0572205d00700f50ff61fe8d7b081625dc397440b818235d42058381006a0ff46bd830f04fe30dc098812f0bd60efc6be80911b1e0b946b981e50026361417d8d531b11102e1728d7303ca004c6c28507018235d417d81131a9e3d84048816087fb353c1728d7303ca004c6c2850705f609be2f0818da11a513422d40c1802636141728d7300d20bec04781e1018235ec2498d7f07fa25dc2ed818d1b1a141c263876f100e335a0c6c0131b0a254c1378d8f0e3a00bc2498d7f081600a403c8977086203ac1728d7303c2023c0c6806905f6044c01b80230ece1e3c88c81950266152c27991aa892709bc6c782e51ae6078404780131b0a0bec0898029005e01e41838d4f086203ac686810f199e35dc6c481790976360486c8f491b1a0e0469a443184de363c1728d7303c2023c0098d8500d20bec25b84d109ae1dbc6c38d8d100e10c21fec26f1b1e0b946b981e1011e004c6c2806905f635fc4bb84c50ede201c1fe84d109ae361c6c68431883e141c22a43fd9afe25dc1728d7303c20bec0478069098a1dbc41f87671e9610c46c08381081609bc6c7818d272600dc0118029005e01e461b83fd1b1a19646be8493018235ec10e80131b0a0b946b9850703c20bec01b870d0aea152c2aa8d5d1b0d19660098d8505ca35cc61b8079031a4e4c1378d8f1afe102c21883811b020ff46c68507005e00a4075897703c20bec0478069098a1dbc41f87670f1e044c01b86590e1a15d42a585551b0e)) (q (ReplayFast.packedGroup 6 0x2822d3c5a70d4245cc312488f84ce1adc861465980da19623ddcfbf201109f628a92a484db249c382826d111e1c74455827d07a2075c49986c10dfe1c1436191930f7612d2499d2392355249e136888f04fa44243c44919867e105a136c8ab04fa0f440eb871d03f2135c136910d126509b61e8921b12321c740fc831309ae15ac1368927126706842c9492780ea01cc3748e87201509b603a807112aa256445488910a6a14dc136894a84fb07e438e88ab09ae3ed41e581a1033a075c2c9827d003e50240a349198e3a135c802872f228109f638e88ab09ae0f2c0eb819d04fa40148a0872d21d218b436188f1a5f212d213ec88f221207e438e88ab03423ed426b85930796075c1df819d06ae23c42dd865d0c5212d4031842504fa08d476389189247077410149198dda0d5c38e831309ae49d480548f18e3a22ac1e5888f09ae075c0ce91fb219e1b0ca2a8343022122ae1e581d2911f1c740fc831309ae40ac88f80971f0640c2445c181224121e60bf942490df14546d948658272288241fc72725a5031608780c4900b1b8c2c287e18cf21c7a3e3c44728e11eee03192fd089d1ede04e892d1bfa0b0c70447afa0b211b23d5c025006a050a3d3c0d526811e5609f813d24e51e2ea3c84b48f131cc48ce47858302515c79791208edb130c898476799c612ec9044765a102507239fc12725ed1cee09181a88e6b04e40c387891df91cbe39690e886030c1c180911c8e3318a425382ee8d4718b431983468cc718c490945c38b86099a32cc91909921cfa30fc63305620f2417746138c6e433a12dc13f04b517c69f291752152110c9b545eba63e3bfc97845758cba503a2acc663204514861eb81d08a1b119c262c27b0bf510c62de84690bed0bee31f82fa882b0f4c127904c84b7096c0ae44018a8252921feca3302722b4a1dac09b00e60c44883439f8136133c7bd43999ac60e646de81831a050e660be817719e10e462e0927e871b3844499436386964f0a162c2c51f760d8a17dc6c327b90b963bb813a854b0e1c2808f0084df3c144448e990fde190499383f484d318cc158862884cf127c81e422d8c7e2fd2111c63d04a639b210ec31322950636091942880a303f4028417180aa412a0aac63b21dd030e07f9046817f0f341cf40798cfa1a142688628807b12646a84013802635ec491803d00f20552009cd810026362401e8ccf019602fc8ab8d78817f004c17b828d1afd01e60098079021e35fc17a8d7d05f2363c17b8d7b019613146b980bf1b0a030c3a68d25031a141c0b88d8a818701e40878d7f00260bdc6bd8cf31a3502fe00982f51afa0be46c782f71af6334474d401380f2004c05f80c30d4612f425f8d8d1b1e53046c040c3807a030c0aac11100f1030e05f8013134e36246c784bd1b1a34d46c040bf802603242628d7300f203b401e8ccf070202fc6bd871900260e0405f8d7b1b1212f46c689531b0a03242628d7300f203b4068803d199e044420087af0a2244e205fcd8912a6361401e8ccf097a12fc6c68d8f0be60bea009c0131af613146b9807901da00f46678067043a05e46c08d77071a0a0c20286a3021e35e45c48d7f017e030c6c6815d0766055496e8d8519e6141c348874d1a4a223a0aec3512875055606180131af6087405f8079098a35cc01e8ccf02f235dc0878d7f1b020e342028b89050635e435180ed00ce0ecc96e8e9b0d22223a061c21d098a35cc01e8ccf02f210c46bb40bf807a333c2628d731b020e3403c81791aee101408786a303c207946ba8d8d077a3ed405f80c31b1d02fe03c86a3098a35cc0f28d8d03c235d401e8ccf186e0bec2ac8556802700f466780131af2086403c80ed017e1d3479e826902aa1ecc1168d7f1a5a35f47d684c51ae6263c1df920503c235d20aac0131af2086405f874d1e7a09a403c80ed007a333c0338223131e210205fc0131af200f4667804302b9004e2628d7300f2034401e8ccf002608740bc8d770d46099c3a683311b0602fc3d88f631e5a201c0aa8091012635f44af8d8682ab00f46678079098a35cc0bc8d770d460cc46c1913901da019c3b491b902aa36349468d851ffa338a05fc079098a35cc01e8ccf043a05e46bb86a304ce1d341988d8304de20440878d7f227203b47d682690bb6088c0ab80bf1b0a268c348850d08ee471c6c7426f807a333c0038ce284cf00f466784c51ae6087403c80ed00ce3cf44c7884104460784792898a843b08b46bf898f043a099c3ab881b00f213146b981dd1aee1a8c34888f084cf01e4076803d0102333a10ec21d00f108b64c784c51ae601e40878d7703ba0876076803d199e019c420839882e3165c6c6415d85ca01e2060c81b1f5d02fe03c80ed04dd01e61168d85043a01e426981711b1901e61168d85007a333c10e80bf1ae60a9403c81e11aea025c03a81e504ce363205fc0bf002601e40b540bf843a0a941168d8500ea00f46678079017e35cc0f081e51aea363404b8266817f3624152822d1b0a03046bd80bf12ee00f4667851902ba496a10ec2a5045a361403a80bf018235ec17b803d199e25dc03c821d1afa0e446c180451f16024c6c384cd223d0e4610e8d7d01320a941168d8500ea02fc0608d7b05ee00f4667897700ce01e421183910ed2024c6c384cd01d60c346c783b50bb610521dac0c11af6) (q (ReplayFast.packedGroup 6 0xb2403a80710052007c30285e11b7e051c1b08ec71c02086412240e381be26ac29a86c90de6221c3a3807500e2061c0c480410bc237dc2cb8e17292e386206fc0e3128903464a289ab0a82232c45689451356037c06882150a8e24d4070807500e601c40ff896b12f2257407c8df30bc237da07cc9351d26221c3a380e112d61b2444f8029003e050c06f80d1042a26ac29a82c900ea01cc037815702a2246c1d089091c6617fc07c8ced1b9e3754229906681c3251407080e39356151c4bc40e18c0226ac29a807500e617ec32080e123c2038c919922b0ad61d2c2a0895881c701cc03a85fb0c823a644c840e18a6a038437191dd11aa25342a0898081c301cc03a85fb0c82038c070900b0dd61ba448e8d871321235629a88d50c1215044c448d59bea252c4ac92330b0248aa300c9ab12fe478430086e323ba0f9c29a8935244622243f7807300de37fc71b82c90de20ecc49a824f11aa26749a688f291ab0b2437883b3049e24d4216860911aa24a4704c1ff227537fe45a88bc92ff01cc03a85fb0c8226ac29a8e9912fd22d630488b49bf337fc6fc88b29bff14dc4564dfd84ae4a1a6fac07300ea17ec6f8c6411d3133e6038806f126233e40bb8cec9357480c4a249998e5a437a4b0c607133123be30189aa8bcf0f5c05b85098c7e0bc21fcc3d70c7a43ba164c2c911590b5e03a80711cd60d8403a80730052007c0a38de51bb648cc2f088b885930b244a2893500e201bc014801f05ae051c1cc91f903f615044ae8f6f1d250b264a280e101be01cc038806f05920e344a98e0d0a6a0b5c1fc897f07e24ffc2f3896a87f30fe46f8891a87f30fe4038806f071a14d4747887d10421b34709854112ba15ec0ab896109cb139428443f98ad61c942d142d79bea25e2164cdf512f2037c06882151b8606fc09a83d503f61b0c49a80e105921b346fe8dff1f9637e4379888711120d4476483c30e8e1fbc16b9091030e0fe4316815711dd37fe164838101be03841f84dfd928a01d40378541090d0b2606f80d1042a0f5436189451bfa150489b85990e16123c31882c89bfb07ec49a891b23be1b1484f8df98a6e25722f3c5e71d3137d68f780e101be3b941f84df18dce477a6f7c07300de0a6a300c07500e616ec33786009bd3198c35b90ba9baf3a042838e1a8deb1ca437a4dd38d7613dc15b83c29ba3018c9c44dcd8c66430435786b906ae07e43858715212537261e086bc83171b2c366891c81f308047ba80f90315371e22391229b8b055c7934dc1806e00a46bc8ff1209936ee38286ff0d2d36de7db87429b6b025c95a48c38dfe1672167c6ff0e0e105a00ac8c3002a0b3a670cce102b51326264845896271b2c5894db1897213647b880a29b5f18e47dc4da5a4fe4e8221ec7ff0fea10f26d1c1ab253d368635e84f789ee13d401d4d9f8c7e12d26cdc10f080e0d1a6b2c5a503da167247bcd650c45175e94088f70bad365e13484d121253566345868d1ab136566ca81db03c237ca6cace1d1be109c60be82709b273a2c3124d9187920ac47c44d8f834e13dc0994d8d9d7242ca6c5c099251d36260478f529b0f3a3c74b92f09b0b13bc2964d8389ee050a117c4bf045d30466088c170c0630226c0d11921d935fe02080f702fe01ea4c1c09105ea1da2314c9830c5135f6396869f096204246b94d7b8562505a6bcc3a121f935de98292289aeb1ad435c85f89ae712c492f84ac8fb71f6c1fb4d718ace2b726b7c7031ad716742d2856b1ad535b619b90de9ad707ec2ea4ce982f633a26b4c7032889359e4f58a3702722b5a0a4c0550291359633990789ac7159c59f4d61848e094401d45a183f616826afc567176535761fb87e70fd21f4c4408f9c9ab727a451a813915a9355e6ab8e2f0d1a38ea6abc6910d1638c26aac12b02d9354e337911c96271b343638b1290f3076c43c49af898e26ba6a7c0ff1225352e31a90b49a7318ec858442d8b8e10b269bc4c122a9269e31f89a69a6b12ec81244318dd210c238ec71d28e934ce31b84ac9a63527ca514d2d81de517a695c03f1cf534a637494369a4b13449554d238c6e503268fc1772845346e27f94209a3318b48f14a5f8de2297a402c7251009344e31790389a2301bc9f74d0f87aa3f72683c35d26bd340e1ad909a85930d44164458f8da2163a67bc0231f29297e3638a5e96e71bb45b94a7994f22dda679c72326f9339e39891a699cb48bc693493f927e0a7266fc0611e0510260f094648723130c9388b8310e90c2e0388099044a0484030803b061607d484883bb1e6e0e440b543ff87fe10243854cd7861a18848484cd18c76111c2564ccf8fbe0e1261bc6c122ed305636e8e6d0506476a5fac4891fda121a5d1c6a5070926de26b8682935b119c836402d8b8e00b24d3c4472561268e36e8ef8931f1b04903498b86220a724c3c109104d260e4c18c0d0c9a304a4c1c6450c8e302a314cc11182e190c60a458d9c7238540bc8d66833716340cd46238c52188c186868492ef1cc4864492da92a1a7a227c063089d1ede3db892d1b2525ce29781211ed90e260ab83888e6b055c39a496584c63b8a4afc2b70469255e37094d892a738a470181791a752546187827e927707c41f84933879a0eb41bb86b52751249e2b38a708fb71f6c1c248ab8c6246fa098c62f02611a86025843928b2) (ReplayFast.packedGroup 6 0x3fc2479c01f205523be00f8ebe81d7007c075403b803e00ea46ac3cb243a1cbc21643618af616748cd83e706c108ce00f88d50796184c11986a90d5600b41f583e9120e346407583bf1de1235600f857b0e36428a460c3c70d86184a390cb7516de2cc439088d513a21afc513872516ea07fc4608abb02724f2c537823f21f648fa460c6bf0e4a2dd41f483eb0ace23045b68b6b0af64c3c9e583e702d629bc2d18af9063a366c0ab93b08e4323643908b6e91b32dd45b788d58c122dda468c7250d8622d2465c63f1f951c8639086bf116923062c08543229122f623a90929173007c5a248b5a79622ac01648b38a924bca456c38f287d22a651388a78ace2db2452c0b9004e3b0a119c6370e4602dc1168337262208cc7af489f8c7e4bfa177c63f016e0bba41fc639107d21b61e48dcc8e8f007c86181a72176127c31683bf0f76189c81580a9815212c2365d2af02120d1a133c267077e430a133c631093e099c31385bb200918ae85d86b70c3b127c13383bf0ac1180600f84f7285e00ea24ac57b0d6e1ac42ae861d080511d600f8fbe882715ec8a4440f8a0e4eca206c66f281d100e2bd911084b7096c0c54399803e12521c9c01f04924f842e08da0815702ac6c843618a921b940a58d09232d0b5e3379198859318cc385418b803e4a4c85282af09ed062631d84b481c3079c0df821481a3071c0a240758a4e1bac23a4073803e04fc7e640718e5a1a5a037c12102d500a61c9816a803f034400f83b1005100ae2a38eb68053251400f85470dfa007e00f862b0c0200ac03893fd00de00a403a814680e3007c06880290056051c03886010682227c38e8f2a80df007c06880290056051c1d58dee805701bc015818901c2034403883d10c02075c255840c80df00ac0688601068247dc46088bd0c5622d2015c0d10c0210446e180e1128a111c068860108220ccc039806f003e00ac4564189803e1b0c30080d1066600ac360826100e601bc201829a81c306244a240758e8e23ba038c0d10052007c03a80e10756062c03888c083170344070818b0c020d0445e82c904ae22d2164c0d101c20eac1e68029003e050c1bf418b80ea00a400f80e101a20eac038c14301a201c403790c7073247dc2cb82c881c30384454860101a2229403a8e3303160b5c20984112325038630080d1003e00a40a0807500e201bc719818b073222e420880e0831715044a24075831601cc00f802911aa050403a806f081e0a6a03ac18b10da2354365940501a201cc300834100ea4cf41b046cb91661b2c453418b90da235406883a50316232c453c8a71bf222941a58e331e25232e43680d1074a062c3008411003e00a446a8141123601c403788cb11a2243c1b1813901c1232e465853706c62422436c01f005223540a0860101a20ccc03888c111b226344888139081e23cc1d289550f8e24bc47f886c91e7230430080d1080e47da207c60101a20ccc00f802b051a09848f391f70d82103a46ac0d1075623541a890c691df18040688341136223bc4d048d58052007c0a148b981a201c40378399082233d2456c2610535097612e863d1fd11d1e12b80d1068222b43a38961115b181430489a88e8f03441a08257133918063008746913f0344443c63112ed1d1e484874701a24d841d2891a8e8f25143a38978900308dc2f3474780e601bc90185351e2118ae95e89448c030344039806f07560a72229c73107a220021b0c8c1117a181c45c42c980ea01c491242018c6e18aa071c17902e6306a070c93119d233e206fc237250d03464568945135615044ae80e301be05e40b980d101c20b2403a806f0052007c0ab896b12360e840a391e4831301d4037848281bf24d44d5853501be03844a285411ede1bcc91186c91309054608e815081f312ec22a40d19356038c4a2854101be038403a807300de03440fd81791a7e03e42b5850725922614303898881f301bc03980e301a205e41648029135605cc677801f028e47d46a19231126a080407c818900e601bc07089ab1a8a16543858d411a46351c03a8d3f09b220547ac836108b6451c69e436180e601d403785dd1a7d0626039807500de34fc26c88151eb250740ab83a1123503464d580e301f203441648073005206241b0845302ea18047168dcf1d8e455c713460180e6165c7338ddf038e061c6d6445380e601bc69085971a890d864d580e3128a1504283895c831301d4039806f1cc234fc71581751bba071c6d58187807e47320a8c54b032103e603a807300de03e425d84bd1a7e398c0bc85971c5503e603a807300de350c7308179098e38b42cb8e6681c701d4039807101c6381407c84bb1c0d03e6039807100de038c67e82c9126a0544100802902fe36e47638dfb008601f43ab881b01be03e4703860709bd054606f89ab0a6a03e436486f3110e1d1c039807100de038c67e8075030e381207cc07300e201bc0718cfd00ea38144d5853502a203e44438747030f381c0c384bb008247320a8c0e100e601c403780e319fa037c4a289ab0a6a0b24014801f02fe36e42a08147130a0e84911892510fa1f541c140f981c2037c4a289ab0a6a03e2071c0e301c225aa07cc54124462612071c07500e201bc07185e11a09038e49a80e304020b2403a8071005205fc07c80430bc236fc7638e0081f301f43a787a301be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb405f86e7120e0fbc2e240bf914e0e5c1ec80bf12ba26224e0cd85173d262652f872d150e143495186410a6a0c545a08989177d261e4a6859c91ff2e8429b89e2914f0e5c05f88a711fe261c286853514be18145e3872d25460c54543864113133dd4687874a930f02fc30283d9168525761cb88a711ff150428648a7914e2e2c1ec8b35072e09bc462c5350a1922ce2a4850c914f02fc3028b7090c31cb4543863710c235f2452cef31dd91ee619b82b10895031639680c48cdb2eac2b38a2e833713bc0cd46698c6e22946be46658c5a197434b43ed87da03aa2a7c2af05d10f961f183e501d510061ce83e320890d6631b8d7c859f108c98340c58c6e261c95140bf8dd60e5c00e827b018a34a41ac83a5068202fc75282970f72015c49a8261073a16fc2008d4729960b3c7f2450d803a14321acc397003a0d6429a850d8e5a229a1acc397003a153c2868359166114361ac8b7904de0e5a242c72d2545100635b851f26790f86032936c86b30e5c062827b003a119c28684850cd20d642c1840101d50d666a386b704f61214233801d259a2f844ae899d010a0a640328482818b0e5c3788359018a19944c48ab113820e5c1f08665018a2624563866d0d8e1cb46f88b85062a168c0fd8f748ccb03141cb83590cca2cc2336c27b0ad61d2c32085fb09a619b2432c55d1665199606286f114f203141cb83e106b209ec4328665116619042fd866d09a62af496448b3872e1d2c2b586f1116519964ed8665145521961cb872d10ca199c9064865872e031400e866d0c8219a448488651a021d2a432c39707c203145bc466d84f61bac6ba85f90bf61aac3d740c5872e0d644c480c510ca19b45594865938614dc564466d818a0e5c1f089890e5a19b456b86c7138628440ff8b091ee919b61cb86eb04f623141f0898913d603146ae842d15cd03161cb83590de2031433680c5072e0f841ac89eb11fe2d2c3638b4114ce272411f88650bfd23fe062839707c20d646ae8b4a818b03141cb83e113d609ec24293990dd6231400e8d8b04de23fa6c5c72d132215ac448842d177d27ae19b8dae818b0e5c13d8485003a4e6429a89eb12b21cb431b92a3219a35940624d5d84f612149cc872d003a26442b5874b19ef1904543c63700e127ae48490cc91ff27ac51b866583fe04e46ae45c5933a4a8a242c66708ca17ea1acc27b0dd600741d283411d4a39943dc8057090a0d64a6585c504c1121602b83a504f61bac9ef80bf06b209821f0c27b003a19948cd83ef07da17ec26993bb01d50d6601a835907c20e72214c7cb06450e5e242889b08521214304839716e9226e304949a885312143048429293514ae2b38bec88530f642428a87090a18244f284850a5618245a3922313ce22240ff84288a570f642428a87090a14ac3048a328a57121430489e511fe18245a3922311121fbc1fb8609244621f40fd83e717a20f2c44d8bb1112206842b58b7b272d12165dd8d79296233dc1cbc541090a119c2a0858125ca14ac1cb933c890b119c376801d04f64f7c6a3850d26f216ec9d692e5007626dc0428307090a019414c4cf797760f9c1ec8cf69b0b14dc4f04d798c0e2eda67bcb4113c22efc67b8537173d23fe37583d5069e00746bc8dc10742413413d88ff073a34a48d64989874226221f0c3e102d533de78288890fde3a644c6c68d07e926267648255082a0f1c3618357003a1bac13d839d19ee0e644c69059267919e633c93df04f61bac0428087126a0e741f690448cf3119433c84c4817f0d3c05f89891b0304841ce4d619a0646d26a3c27b26e52626498942a92331cfc87244f189e22622109c213123135161a883c51db60eac12a8ee11b86350e09181429a830d441d590f49a7f1cc44554927924e281269ec1732675348e32082370bd5096e0d083cb06a2096c690c1f921d934662bb8d849a1f07ec6804d0587ae4192680c56b259133f65ba8b31269a29ba67cc6710ce603aa67ac671238a133483c4cef9432159c57d4ced86520cd40754ce981aa0c440448298958b03ec77a4abd81ae039c10a47e185ea392a2c8c6e50b221f824e0cac5138214dc55e42ef87ae0bba4a3c29b128e0a5a4c5c5f30531251e0868088925b0c1c4c548d583e24d4a119c3df04651c863d5837c865b0cfc196423384661c8429a89470e46229e31b8735a5e624b42d2454fa336161c2a7423384661afc5988b6f0e422354513939d15764cd457c910d13a22dac0ff873484671c845b789470466289c45383618e460d8200fc01f1ba5337e00f8d8a96db007c6da4b45803e368227bc01f09ed26c600f8da49357007c66f49a9803e35824d0c01f1b0124b600f892c933b007c7d547bb803e1eea1cfc01f073d1cfe00f873e9323007c850498d803e49ca4c4c01f27451e5600f87948ab3007c2ac4985803e340210ec01f0439260600f94d292ff007c86a4979803e42a24bbc01f228525ae00f92d092c3007ca5a432d803e0cb24aec01f2859256600f90d092ab007ca54494d803e4f022f8c01f0be1252e00f8d0e884b007c2124589803e16222a7c01f0a9d251600f8fa4926b007c78a4931803e4f82497c01f2231211e00f88468887007c2214929803e4652492c01f221d247600f911e9237007c89f4911803e4532195c01f0655243e00f908a9213007c84e48ff803e) (ReplayFast.packedGroup 6 0x334431d92b31a721adc35c85b712f2514c23f81cd0b2a2dec2518bdf81d24c020e6c70b247607325eec0bf12ba0d8400e8b678e4a111c8918ce7256634e435b86b912f2072c0e6c1c5039a168c6d9813287c325741f0836096bf055c8854b2b8246051a4aec95d03122c9e1b08b2584ae1f1a587c56716312b3e5ee860517bd2916a6389f292bb25743988189146f0bec6a2495d87f60d844ae8a37128a28cc70489e6946f02fc29a89e51616323451989e717762f440ff85670c0a17545d88bc30ad64c524aec3fb168d06260c48a3712ba181c5674a3786c24b8c0c4895d0c122b324aec18907f62b4a3c1ca370c0e29121b1c2af046906261b080bf12ba0d8c3038609176e2c1c22387c7134e062411b87430f064c0a1b1c3fb06c202fc5878a33178618145dd8447134e06241b187430f0525764ae8ad7a5c60d824aec3fb15ae18248d2895d243225124aecad70c120fec1b0801d0a6a27049ea895d0dd2119c2208059010e4de401d8c8d09e64cbc2bf858301d609e48fd85fa95af0fec1b080bf161e28cc2b38363176214d44f28a7f89de29862bb932e86c72c2c1b189e693cb27945d24a37949218145234a31817e2c843028b2692e748645304945817e2c2c3048b04918b07c438a48618b92514233fc19d00750fee4f583fa8cd706940fc856084bb0f4c12e4587907618321fdc3fb0b0e1c8c31b8f770cd5161e1fd8723003a18dc6be92a3118233cc2c3822687f70fec360867f0c6a39121fdc3fb10c2231433f8945085a09bc5a049458e5a3cac77b856b0a6a2242430cbc70c0a2efa33fc3fb10c119a605f8b250c0a2caa333c4b528a64b7a27ec35f1b1d0c3e14f829d061e19fa1fdc3fb27321cb400e8a872546199c4ce81f9132110c62188255049219a20cdc19b09de2dec95d437d87aa13f41be813f0e7e25ca27ec6bb06aa3db2218c3d520aa0dfc09f894481e71ba4233937909fa17ec14183d5003a10c4079807306f919a61ea8073128a0de227ec3d5003a10c4079807306f10fee1b092e309fa0d8405f801d0c6e4f245438d7d0a1a15047dc86410cce122c29a8b13062a0d0c4ce86f311121fbc51883fb03f64b242be86691ebd28c6379887f10b63a645af8a7f16cd281e1a883c71d9224ee49d8ee09317018401d44fd9a8a13f2390c3530e4113f61b092e309f9252e2b585d48db7262c24144fd817e18dc9e484fd15422b5c327ca870a1a190429a8d8689fb02fc31b93c9236e252c4668a1b146e28bc5188a0714420d2c2d5823f267e4da43a28fff0db617ac793831709fa193c08f8d1c929702fc8db85671296343c46293029a1f343c46286cd231206dc89d4d0f94ce08fc5a0494b8c6e00745818d7d1f72125c4ce857d044d1e0e29a8488889b007431d9471089a252a1b0c783228a27ac1b04d01866e33f612985e686c31e0c8a288c50f0645141b083cb085a1cb461b8b6e86c31e0c37888a906c22182335c72d003a2a1c951866b1322161e2c3899c961f46bc78d48e18d8e1c423c1c78304461e0c2ec8b0f017e2be455d88e1046e4c7c3e987e719fa1e0c67fc6c119d318ec3c44ce78d8218ec7e54be187ea47a48784bc9828a004a470c8e10f052c3e3c18223161d2f063e887d51dc52c3e462878326e2095c3c1937127ce08dc9da8635017e2c3c39686970c822f02587cad726062c3a5e0c74b0ad6089c6be48b38a92104a3c1d4b10f061bc445949658e4a0bea3c1c23316f225943c18bc929620cdc31c8bc0979302fc57c4bc19b0e2e2e3208b4b8e5a1a623c1c783118252c23c1cb7912ca176c5a5878317162b023c1cb4b0f062aea5c5c0bf16963c1443e87d5112215ac74c8641003a2c149b182630bf611ac6738588969702fc782887f0fa62aec57c932114dd1e0e05f86c7160a0d2c7898b410f0644ec0b98e2092cb2314a58414d869608fc99085eb26d23c9c3e886410ad605343ea89651b191e0e782887d0faa3a5443f87d309f60d2c981836525e23c048858ee303ca349c3c191d0966b048467f49078b6e241a05fc3e7017d263e1eb898e9613035c1a34a5f860e0a5a4fdc3070539241e22291228d932dfc0a145c58b66476c21193188a6f13cc2e243e18e623baa05fc0bf0a6e181c1f08d1313f602fc48383e18a6e181c1f080bf003a1b2452f88ff0de621f474a8bc1178e2e845b88645242a4c742b58bad261e18ec2f849fb888e2dc2483c5b51a260f84375827b23b6108c971935c8a6f241c05f85371a26111c5ba4537920e1b244fd83e117a22f2496a8ba50a6e3a624fdc9070d9202fc5e18bd116ea334424590c513f5276e3988ea0914f13dc2ae46c9920e02fc375827b2656476c26a91fa8d07095c82643e18d06181c05f890707c22dc42a086c88d0702fc48386830a6a2dd4364c6ed003a18ec4c485f102ca3462341c907017e0f843418bc30d921bcc43e8e9517a24ccc5e446838dda1b0400e862f250e344c453917506ae26121f0c6ed0d8200742d9827b2656351c8ed8d2908d63bb44ed82590c5e0f84341425984b2092c01d43e1860e4ddc1f08ce893b700744e4ce6d22ea096401d4989888e33446898edd08fd25762a0937a920f02fc3968d6d017e4ed431a872d003a2a1c9518d7d068613441f248a78d8216d47764443803a110c4bc85d08b8b1bb49d543978ad6502a05fc01d072e)) (q (ReplayFast.packedGroup 6 0x3c7410984170b3e3b2412a8dc30286095c11b85350a822c4c98786f309e619b443f887d08d221243ea843706f2172c1318ba2839b073460844698c6212d2229c60313fd020e229823101a6084c041845d86a2370c6a190ec88a7117439483511b863b2412a90f50d86050c0918ee121d20d441098dc31d92095422e8143024643b487a80e50e523484229445d86a2370c7648255042611740a1812321da07e40f5859e88bb0d446e18ec904aa092487a81fd04261b0c0a1854902463b84876891b0e5e0394229c93f082f03940698346879b110423f43ab8ace2a2a1cecc090c8a300a0e6c1cd0c0e1824600437f99f217ea1a9c5c106fd084e1d58dc31ac609241e683ab042608040fe88d108a601cc14783530b110dfe24e903c86f311f414e436f810e12221aac7010e8611f425a435388ba1104241420184020f341d5821304632e1c044805506fd0806118873116ae08c41d58453060a080448683cd042603ac2bf8f2a846308c4a18823104021bb41d5834f06a60e741e686c304f6145c44388a486a70f345cb42319ac6093c6b18731075608041e681fd0462105c105893306de0de435d86b506aa0d4c4a783ab040224c42348be286df08c40fe8d6300c20f341d58731082e082c499820104921cfc5f186e906dd08c611883ab1b8508c66b18407049208c4100436f86de253a4eac49d20190dbe361829f00c20dbc12483770bda0a72499cfc327ae05a248dc5bb06ed0eb6316869e86ef3904278803a8463221c39889d70aee168a100c3cd04020eac1bb8230840308c41d68dc30462413c11883a711a208c41e683ad12660dbc22990f30402070c93b420191a20804118872b079a0eb448d90f30422168c1368ee5230627545c7858c8463152411888d093af0d441e691a307ba1cea3dbc1570f6d27564eb89d50c06274a57fc9ff15fe384a5c7cb8f172935c672c817d1c052766a5889d89adb35b42ef85e11ced35b672985dd1cb9358e1d58ec891a3221c468407980f218926afc0630d910dde8bd86b504262e1c1bb4d5d81e62f2a6aac037004e050a6a3c6c303fa0d445a24b97869e2e5a6a2c041007e004a5c7d27b171d2f8e4a8829c95ff2f8c5fb856d182d084e398821295fb2bfc3018afc973718fc76a4b8f971e2e6a51acd5f146934e604d84ae972f0ddc1bc80611d612e565ca8b969a533854707868f1c15348636e83af0ded28ce5d88567146534768d5859e9443358c5104ac784662b1a31cc80507d20fac07540338c72026404a803305d934661e38ce6973f2e7c01d4d0f81f601ea50bcd71142d341e06780db068d303e3968d6c980f15ec9754bdd81ae2fd22a7c039066e26a431c83c90a9d031606288ee97732cac0e94533a0c214ca5cfc19d11aa26825bdd211084a08b23b3c41b0ecd0ff61fe89e696cf3da48854b27879218f43608fca95af1e9c487419782da05bc0958196951f06dc91f43e19b3a0f820c5d17f031529fe1ea8dc094c303fca5c420581fe0812423c907108d037606b80dc94b70e546aa42a58da20a9239cc11f0e7123e625c88f88a2f0d3c28b422f85f208ba4c0c095130126b60f1943492ef00c4683426b843209aa061c1df018525862a0897692bb23fc5e24955803a2552102c1df0409037606e8960923751040b68355218d236e0a181231a4251ba410c1ff07ed10d621a86b30bf908d613b8234900322ec1f8471d921207422f8c63722da1cd22c7c5bd24f105961a786eb074209ec1ce86c302ca4f4449844f39606159c50d44e58a6a16921fdc3eb07d2246a1bec0810972401a1b1c8db09050d8613b836283132e4487840f381e6181c0c480bf160e2b5c0c483fb128906262c780f30c122ee41be8acd03121394366836113822f746468b41177e2f843228315063a17ac4008a7c89cb0df42c786cd01e618241b086f310fa2b344f08bb9069613945cf8c8d12ba2efa272c7d51df50df62f884e50a6a163c36680f30c120fec1b080bf003a270423386e9191a13cc5dc8bbf26f21c741be8b41049e2f8418e8a7c89e7270437484670a6a00749ea9309145e11049bc856700762eac2798a6089cb17c4079858f0c1226b45dc86cd0c1200741b086f310fa20844f0895d177e1c944028c8d173e055c1f4899107c215ac2728baa946f150453f471d8e620eac108843108a6168c23084410e3a4c924d6c58f01e618244688b41145e44ec0ff89e092bb19146c348d18e6228da2f8c58f294203ca2c7c36125c60d845938189003a111c4d38cd10c76448c2f886b70d6216dc2c7854116f64d922c7cb2703121b0431d836113b61f1c11b86cd01e6181c05f801d16ce23fc9818ad114b62adc5478aec84b71c0438182e8839b301c3028c0e8337068487640f3839a25741fd8361017e25145dd86051786096c2a08c8d0dd2119c5ee8bd101e62b4c0a68a83033618fc05b822d104e3d7c26889ac84b70fec0e689e7128a27945d2815704b62b4c1a58e2084b70fec5d289e5039a2eec4f38945017e257400e8e9310fa20844688bd10b1e2ec42168d4104b52f762a0823081e7119c07993b727b1066e2bb819a87c315ec402872525d619ec4c841cd86c24b8c4ae8361003a07342a083e10e0217c44c48b7b833e4b0a1f0c36112ba0734360863b1a7248ec8c941cd817e1b044ae8361003a0f845ee84472246) (ReplayFast.packedGroup 6 0x68400f86bc84e70a0ca454257a34608c439d40839182020a118c0e505720dda042c62d00e1020e139808504ae05741a883c701060ebc109823101e60dac5b48c17165a27fc609867d0c52303497885af112a216c1b6937f07250db6978889d0fde225442d8c131532185c73a82a107ea07fc1e182bd057e29340e18da686d702141b5825708990dae1b58b2501090dae04183af046203cc5ce836b010a095c0ae8351078e08c404183af04e60dcc03180f31a860f0c150836d2452225444e885b0fde4d5c4fe882114950dce13983c7010a095c3908951078e021412b815d06a208c410986c3271e3a9c35b86b10c7a213c6a1805509e50db60798bc486d7084c041808504ae08c407983af0f8e2ce2139c5d9010908c66fe8085810a084c13980f301060ebc314836d07260a841188c13181a301460b86cf113108c604183af010a07341098083075e13c4042827306da0e4c15782a1049e05740fe80f30c520dcc1ce83d306d61b3c44c845f046235da1e9cb2918161b4c44c439d98062ffc59185af270e3ca4a3b4393849e0d44109880106521ed21b9c0f316c6180c5ae436d81e618a41ce836d13fe2da45968c171cea07fc0168a4c86db0e7407993e286ab15ac3208de884e70db410984f104e60f541aa427386da0d541a883c703fa13c4109808306ea04fc09e847504e6275c039436d86a2084c12782b111b24992139c95f056e09cc1e64355810602141d7835506da0dcc51a436d82ba0954124821301060f1c1a8836d03fa0ebc36184fd0726180437743738cda18241bc436d9a1207d48764355810a13c43d5895101060dd41a883c704261b0c1b68fcf1a8643b41e180d301ce105c0fc892905320d542cf436d80c6016c234423183fe292a042c231049e13c40fe835102ba0dc4042836b80e602dc2208d9e810b020c118824f02ba0d441e9821306da0ebc278836b010a17ec14580f30906018c46d8a34810b4edc8768d43010a018c24143718b7e0d821b5c231049e057404183d30d860dac14385f50bda1b2402d850886d713c42328231049e05741a881fd06d60dc423d847705320b446cf437189e211940418231049e07f41a8815d06d60aac1b88087090e03aa1b8c083075e13c41b68231049e0d440ae81fd06d603cc14c8ced05a207e451a8d9f0892360c95c436b9dae22ec6a18ced085908c6041837306d60dc4141837506da13c41d7821303fa3b84684893b13b217ec230893109fa0674118442d810a0a621b9c21301060ebc1b6839d09e2155c1b9853508590e76079839d180a2a4c5918c0925ea2d721b9c213078e0d440ae8e8d06e6163404387b70bf627644db859e8f6f07f40ae879508c21194039859f03f225da2c6c21309e5155e109836d078e0d441b9815d09e21eac8d18d43010a13ce2ab829886e709e418483cc86db084c278836d06e60f561ea81fd02ba092412a89d7173d0dce2c68372879b0fc41bbc1f107850dce3618351078e084c3188fcf06ee23141b9437781061b0c2dd835106da057412a81fd04920ddc45682830bf2447493486b312620efc0994373a1da0f0c0698d251ae50db61b9808306da0dd42dd84f10c62409c4eb87b700e50dce04184f106e602140a1802f0516021c1e6847d08f20dfc243c1f91eca167a1e6c4f106e60214043858d017211a21b9c7bd00c616340fe808306e60db41ba85bb09e2084c1d786c31aaa1eac6af8d4312321acc36290ed2186105c1e68299090e098c29a8a350de621f444487d50fde2884279866d13be0fdc1c1860902ae07fc51d47bd89e21ef4241494f9502270249fc9e5179d1ef627884610f7a163477383cc8aaf2e2482f43cd81060dcc1b6837504261b0c75d85570532105c1e648d986522002468c4d70b251ede13b895e8b1b0d440fe85bb049e499484982b1066a22ec67c44f181060ebc46c439d873a301222fc9fd08be22644fa445f93fa27fc3228a02879b1cec8764083878e020a1c6cd65042a1692118c0f31469020e46080830d860e340fe83511d92370c21890f5046221641e686ef2366109c22f93c51dc1117e04181fd0862275c11843cd810608c40fe843108be15041e64231871a0d447648dc301063f5c1098e8d04ae43d436184f1140e0354118869d0e5222d44e9867d11a21632278c351010607f421890f509e249a2300c5770c011cfe57b89cf14da1edc5a644f1871a084c39f438d8106084c278894f03fa0d447648dc3086243d4a1c94411d1a24fc0798a0701aa09e44ec85fb08c229e42a48b87085a0e344fa49d981d247ea49fc21309e2253c04183512872370c74681fd086224fc4eb94410a9227641c68d1d04612b160438cf893af1104318849d0959253e3948d2089e3020c36181fd06a23b246e1843104aa04f4278493f834213d42508562926723441bc892d8c124f8a39fc68504621cfa28bc51725aa4b62468cbb7177e191c5dd48a580862b12342c0d501ae1a1221ac5bd0869221e18383468e7f24b43428b09127d19763698711199e225a28bcbd1258a2f3222ec65d00e10de6a4e8bce8107084c04183511d92370c7eb90f504aa050c6a1845d1dc20f0c0fc930f1182277c109835121ea105c42c8ec904aa370c0a1930f03d63c741bc863108d212c42cf847d1a4a150457f8d571a5216340bc8d5886f3370c0f5835121ea))) (q (q (ReplayFast.packedGroup 6 0x164a0ebc0f306e216ec8bc814d03ae09ce104820f19f2354488e8499056a24220ebc14d079615041b8839901e645e40a689d70de2007c1d986310b8e09cc58986f310fe1efc0eb84b5013a02cc1d6892f08f64f6446a8377026a0a843048ad3212e25ca0ebc01f0c62112423e83ad1772075a1d6c5bb003e1b2c20a829e84e715043188273100a22dc1dd83ad07f50dc600f8370885b06741e1419f8c62127c2bc857d096202b407588f70d6e11d40cf90c2882b16ec365929b04ee0a721e2c9111b210eb68448f168733007c0d143718b8e0e620d1c14d039a05340d1860915a605342e394b11e5615ac39882112326253c30483df11220dc21d5c39f09e504460438110872f048c97c4111815a0cfc088426f82424e5a0e6c0b70c7e08441e89317079d068e10892c90c6e243486b88f3015a09b20a6c01f0b8e068c304860501e605341c981cd081a10d20e6c1cd075a03cc0d1814d072618241cb948b04c62a0c99087d104631f549b141cd81e6068c0a683930c12285a0a6c5c7034608c43048605003a03cc3788f1b04de10542168431069605341e482b104260d4c11b931f0fa21f54a2383ab039a26a41af83d487570aec1a58fff1e4e17ac9b4874503ba190417c84cb01fa503c4b68f20829b18241cb814d078a293a0a6c6050c1211741d5834b26424cfc3e885350ace0f1c0a68bd688bb0d2c46b8a43141a4c8411f86a70fa23ffc79385eb26d21d142d687d50636077426591d7070910d629587828863105430481a3142d10b620a81a30c1210b220ac1a30c120074079849f07da0eb45698bd10c12226c6a886410bd608fc54143ad8b8e068c4a2426f834618241188b46834703cc1e980f3027a181411881a3075a09bc3278aec875b0eb407941a38c0a03cc51281a30ace2d421e2c56717f109be2868535243209bc6b341a3834610521d6c13d160d0d561c980f284270ac4932861f06a6025405a892f17be084a16fd2f106aa3c0216cc2b10799068e8b6872d0c62127c1e28ee70962017c05782df05b21a6c44787bb034615621cbc6090c0a0e5a118c3df04610e5e5f68567149108c63048231236e2f42118c0f30c1208c4519873101e60d041d642318c621e2435586ad046241ac85d866313ca0e5a1e2c63f093e3f3c35686ab0aba158c33181f3217e1562118c3c50c261ab48b68230882b127c1ac43ef8fe23e6a1f6c49f04d21adc11843398562365c19c858887ab0ac4a07867307990f1e74a87d50549020e39283ef0dce020c38f858507d90ebe2dd897e874318b400f8aed00e3197c038439d8c5a45c21ccc6050c122b8c518933f15290dce05f83d486e32a6c99f8b2e86d71a3ca1343618e4a4f3a1aec0310a9d08d62df8234856700dc29b42738b76354a133c01f2905095e034873884ab007c7f2424f81fe3522124c41d11f108d61ae836084631d1c133862a842704244c041fd8c660ac484988bb19f201e20b2c2f917f5057621288a6828703d46d8413f87920ac438c413d8c5a1172093c1e519c9020e33b867501d501ce68980f2803f049c0fe83c706a2007c1d086eb04f64d1c785904d024205948da401f81064e74041835103fa049c361801f0b1e04f42ab813f049e0dc4039815c827f1b0c09383510106007c2c781fd027a155c09f815d0f2a01cc11a82b30b0220143928990827f07f42188351078e049c498827326b504f6041801f0b16020c00f86c306a213bc0938d090dc63d0c2c08532803f049c04186e306a20f1c0fe86c30286084c3ca813f07d604f400f8b4507d209241b89358827b1b0c09380830dc60d440a181fd04261e5435e813d090e13e48d984b30d860d4409386e3236600e41e3836b278a468a109c0830286084c09386e30f5635540fe84030af622cc9878639007624c4043916f00c6043c36d421386a20f1c0a187ab024e1b0c04186e31aaa3aec35e85bb12ca095a0a1c12701061b8c1a883c703fa1b0c6e1815d115a0924127827305063b840a18557033a24c44c29059236610d20a1c15d04aa09240fe81271a8e16f42504127824e050c1d789568287049c1d78ee50105049e1ce86c303fa0f1c1a88213082a1a0c826824904aa050c4d8812714fe11d4118414391820f1c109904d04aa0e847858683082a07f41ce86c3024e29fc21883e7046218c4455847524d212744eb862309ae15248c681c70b3d049e1e38213209a0e84785841506a2049c0fe8ee1024635541cc412784260e741e3904d04aa0e8478581431a86049c8618a3484270f1c3618083205a084c2ec858d0105084e04183c70d86232c10985d9073a0dcc118c02d1779084e04183c70d86232c0418213073a0dcc1a883c703fa13dc7eb8d550f5613c411891a3034e350c498806300b612bc8b7848b03f61e9c10a810f05721cfc5e283f70fce216c5e59187179d13de1ce80831b8622b451a815d04aa09240fe84a109ee15ec85c45d99a32020a2c6cc8d0465155e1ce8a3487470e8c5fa4509a7da1a0227ec0cf011113ce268871e89e31eac12b44a182ba13f44984495a50e03ca243c42724891136226869288c300ec25087ba88bf33e488e439d817e0e72226c6b7275d10b65878a1e87ab2c843038b1c87a7197c543439d86e603ca1c9c57b092a18721b9c6c301060f1c1b6c6311f950dae2e086e30cde41642fb401f8e36) (ReplayFast.packedGroup 6 0x205440987510eb60cc41fc44f388d2334a264c0031cae027464880d70a220c5434884c908f621da264d0ff0f5e2dd42f78b84849f395c07687931a55000e72d80031ca60c2c6d4824f1c5211be0858638849f02340368e57097a03b4300824f1cae12f42648d3b021a393417a8e4b0c7a204c405875b09e6395420f876d08dd13ce07680d50c423d7471e909105760efc32780a48993395c25e837b81da496c01f807703f6395c06980cf19223d643a88d2d19ba254c0bf82b31cb2376c090806f09f61bb42878d3501f2394420c806313560dea127ce5d049e39340868d3b021e38a40368e5701a618ac3308871102a20443a884c9106a34b43298d2f12a605fc27d84f28cc3093c726810f1c52043469d8e57097a03b4324925b0993034c7ac8751099226bc69684fb1c0605fc279462b9c52023472b84bd01da18060618f9a849f02340368e57097a03b417c868f28e6093c40988111c521d6c6c4810b1c4a34ec01f860086170424082829c801f34ec6758e3c8007395c72d84bd00060c2c72a862b1b52041469d863d102a1d44253800e8c57396c72b84bd0c561d8c40d863c8c57396c001830b1caa10ac067862b1a7604340858e4d1c520be417a8e5d1c96188476e8f5d246e38f46ed946f044a262a32fc7511a55193e0d78e24866338a401f807701a60cc4696430b9cae12f4069863d102a204c3a8880b0eb60c2c7268109021e04346d48e291a7648dc01f8d2d1bb60cc666e89531cb21464037430b9cae324417c82f51cba392c1858da91eba38f4112864f1ca201946958d3b02160cc41fc8e288c9f49c42aa846f877e3892198c0d7019e108c23c803b08de3b4c2f48b7e8617392c72b8c91020a041c69d8e2919f633ac6bf89531c7a376c16a830a801f0cc472840039cae396c25e800f1b520414083863d1a76019c7148e57097a03b440880031b1206144a98e2523a6396231ece5701da1362001c067102a20443a880c3000601ea007ce571cb612f4076808d001e380c03481e51d51003e72b8e5b097a003c714810b030e34ea31ccd3b0c5700fca4b8e56801f023472b8e5b097a035431584fb0c721fc406180670002003c69d810d1c9a18f472a814309220aec16182bf0c2238f48488e4a8c7b019c69d80871d8918e672b80ed1f3518ae72d81df011a395c25e80ed1d5207ec0338d3b010e252428c859e8c53376c311c6171ca918760da8f3927e9185e0d581af1c4a048c925461392a605fc28a8b351bb5180605182bf0bef0efc72544f380de376a1fcd2371bb50ace7148d3b12a605fc79b8dda84b31b5c32391ea849b007c5664229846e1252111c90704b2211a0c5c99d1ad104ce55e87a716da3ecc099403987ae00e4832809721f2048c129884680732df40c58039006e009c5bd418b845202dc31e84b125663e840c584cd099e134497d86c107ae3f2c68084f304463f241fc892f033a4b3c2cd81d50566048453c8b8f16d6375c7444229816e18f425892b31f42062c1268229055e0bba0c5c3d70c7a1b047af870b0b32062a134ca5704d117d615782b7005911860d384608bdb46940388d5a8623409c67c40798cfa0c4474580788bb310743b693c70141163e3ef838302ae163a2e0cac30c062b0220ac41515c916fe3168b4a8b7b171c05f860507322ba45188b6106961b343ed45ad8de202fc1cc83b287ab3af413643af8c2212420d1cb2d03462c8219cc6311ae509a62da92bf0d820f241f682b1212609a44ea892f1fea430419c88bb07aa3a441d7458fa21a2daa27ec3e70a9d0e1611b8ffe83131b4c0c4838484bf008427e424d84be093401d458d9a8a01ea1bdc37b25f1162e28c816c8b0b02fc03845819252074a2bcd1c70d2d0986112801f04c107366a081cc8aaf0f2c7e5454f87921b041f685b51af60ac495f8353125e0c4c86088bb05b23a444124533847e14ca29bc23f206914ce00f8aac8a5714345c192708a1b12e443a44c78efa1ff428384c7117e490a284c04500f63e7c07b8e2c88e7066c2c9447188e611c406b88e489f31b8437d44f79106050449a8d8089e70ccc67e44318d6610c2278c03500460982277ce53098e396a259c50925b90d6e376835a8943075c9084499a5c6334431d84470ccd121e02e896e88bb16cc483935c889717442e9806513610dc6375837087c718b42ac8696866b08cc59d40ab86ae0f9c86083e3089607f419a80aa889717040ce8475135202c430f435b86b64e9a21ac63101ae12646b944318d6e1aec6b0441595de180c57543fb8da222621d6c685110d0d761ae803a86f70d3c82b837a8743018413043978c6e02b44134371a68e04848da419fa75e53440754071829a01c405b819f01e60cdc6c84071833e03cc318814d0b8e1cb48b686050a1a2a1c9c580710cca14d43208661132215ac3a58669152e4cfc1d042ad9f0e02020ebc0b707ae43e41cb81d2833f529c0799179033e05342e381d70412083c4a7889b0b7633e49ba41d781e645e40cf85350b8e167c4a78583113616ec9ba8ac526f5067e0a6819f016e0f5c00f80f322f2075c98b861e83af08241168499121233b4156844a833f529c0798631029a075c24f8ee70962112404a837107c2067c94a427384c208947f741d781e605348bc83710b76075c139839901e618c42d2859f0e4a52040fc93d908ce)) (q (ReplayFast.packedGroup 6 0x210417c826d1cb9093e0308e2906f634ec02c81051b5200a472c814308fa09c40018a5b1c06093c4dc4143800606ac0d781b51c4a188c6ed402986f634ec0828da9021a3934001827100c238a42898e5701da034c01481af07de389472a850b0972050c1e08001000e491c725402980520dec69d800304e2018471485131cae515c3d0881b0a4a0fe42118a611ca5149672b802900c238a400182710a26515c3cd875b06f634ec0828da901da0282289c1dd14b6380a1fcc1051b52000c35a86bb019e324402480471c7a376c0928d1080530184714827100061ae435a80d3192205ec0148e0286f7018471480d300ee146c2e68e0303ba0dec72c86010ea61d5c3cf881b1f8e144c72a83ef07f236a21f7c1b507dd144e72b84b90c790dee001807700c238a49468e5306f6042472680670b9a380c0ee8e57097603b428d8f510ea2260c289451b80c209c400186b90d6a034c648802912a5018613880030d721ad40698c91021634ec29280611ca2033c06b80d5124a3934069890f1b52042c69d8d2d0e9e1d6c01f800301da033c47d8f5d0142142c71e81ab1c4a01940d9892f06a2220c6ed4061819e035c06a89251c9a034c4878da9021634ec00186b50d76395c0768c910a3638942fb92a111f606cc15d82c31bb638f409280611356095420c85c7241517de069810b1a7609c400186b90d6a3244292c0290b2e35c228dc0d301aa035c4878da9019e2494726810b1a76000c28588fb0b2e146c6b8450b80061ae435a86bb19220afc31442719cae13ec1388e510a4a142c69d8f9f0e9a1ff43be8d351ca6148c30b8e028a1714941388e5109f6000c076810d020a042c2858e4d1b5238a472985231c06077430e8ddb00aa17dc3ae875f0f021e7c20489231c4a06ac311c351255917de72b8dd920d206bc15f85f71c491496292810b1c52142c72985110a4639640bd8e028a1709c472881051b52012c72b84fb1a6a1ffc405875b0a15149627d82711ca2395c69d85251ca601143b345258a22148c6b8427189f6395c29280cb019212ec25c8e531caa4a342918e591c06188c69d8d7104e1188e2118003019e0164497427180061ae435a86bb1cae03b406b80d301aa033c6488d3b0c4638a448789251b52393401f869104e247fc08e82bf1c4a18a66e48e4a8c4734ec300874d0ea61df43cf886708123f1c0898da31c4918067a88d3a8a4b13ec0018e570a4a396428885151ca6380c12786231a76476476586008c47093c729800301da04340858e4d1c52077400a82f50a270eec725424f8006093c08585131c51093e0018d3b02ea093a309c06306a2051a292c0030a6a184c69d8525030a35c40c18e29072a3f0c6ed46138a6a000c35a86bb019e0164309852f084624ba309c0030d6a1aec1ca812b0a463db2292c0031a76184c2928e028c27184c71486171d961d4c7a8461789f61804001461389f6000c06b80d301aa243c6d48d2d0e9a1df42e68e030c0310241de8e248b9b000c292c395025640fa28dc3571a11144e0b9824f9bb6030600f812525f1001640d8cda80070c2c0608d3b000a39640018e5701a6093c72885131ae2060c92c8ddb1ca6148c0374513849e394406780d7000603542898e29124a39340608d3b1cae34b447d874d0eae0aec16182bf0fe2206c71e8e4b1e8e424472e86110c4215cc72a424f819e035c00180d50a2638a44928e4d018234ec72b851b1a5a23ec3ab82bb05860afc40d8e3d1c963d1c8488e5d0c42093c28ec4b91ca9146e06780d7000603542898e29124a030469d80051cb2395c0698c911ae2060c6ed806f0242149428e8427135618a2289c0c11a7600fc0028e59000633743a787570eb6206c72b80ed01a648dc05084d91bb612e431143ef8c2e376a060c0031cae03b40698105021636a471480c11ca2144c0d581b5035e376c71286170e7639542a584b907de49c2289c1051b52395c0608e51021a39340768dd90ec6206c44640c18a26394c0868e4d0006395c06b8c91084611e489e846d0a36418434880c08a27395c25d810b1c5204146d480051cb2000c0698a61102a204c7ac880b0eb648dc6ed850b0012115427d850300de380a285c1051b52042c71492371bb603b406980a10c2606ac0d7854b06631cec71240058006395c07683311ca618046d4862b021a042c7268e29000a39440258691122620544098f5910161d6c69a845b0c2613ec6b6854b036103065c28b74800b18ac0868e4d0c0236a472b83311ca612ec07680051c7a3d740608762800b18ac23e810d1c9a18046d483311ca6000c72b8c910a16001411985cf0d222dd4391869e800b042c7148e57097603b406991ab0a961364409878f10161d6c3098d37246e001472a8ddb0ab6185c59a8e251b2a0642285c47d00b2144c28586bd0b9a4052315c6011b520cc47298d3b1cae12ec07690071a5518a67268e3d001e3dcc7ae437b9b5234ec72b84bb06f5184e07680d3246e028469b86288c03000c08281071a7638a42648f511cae0cc472984bb01da1d5c40d84db021239342f7c6911cad13ce2538e54899338a43098d3a86630cc4185c30b1b510fe6084829c8663324406b8003251a144472b80ed09923934087810d1a760cc48948e5d07f2514c9cd8e550e2e3ad4344853087f302740018c9120c213cc25743319c52) (q (ReplayFast.packedGroup 6 0x11c09881ab003a02fc488915f02a2394c0a49379250a2f1472a84d11ad905468af857f0a3213542318e5d25e61a2c5cc4149803a000c72992851caa109402c8d3b071635b418384d11f6504c60028e2903d2000c1ec821480af0084728801f114100a672680211ca200147148003003e0a747598e5911d600a470181771bb605140028e29004239447598e5908f2394c28184bb0d2236a40d5886b00a900a60108e51053a000c47584791ca612ec7268691052e016400f8da90052376c02380570b9e092c22181291c4a06cc02a4057800a38a40f480211ca20a7400188eb08f2394c25d8e4d0d220a5c02c8da901ea015c10a83f319b620643e6945b064e392c15d826080af36a40108e51003e0a7400188eb0052376c02384791ca612ec72686910356015607a88c7014100a602c8fc4804336a421b8021005234e469d804b000a38a409891cc8053008469d8e4d1b52197c3ae880d102a217c7ae947305760afc71e8e5d1c96089466b830d057239543088572804336a402580290042015c71e85c900aa39347ae92530eba006ca08405580960014714813100a9034e94e8e0280530014714801d005204c46d4828f01a638f2098c4bf097a39744a68e5a81a71724025805581ea136440a87f7087d00a600f8da9009610dc07a80051c52000c72682970d2200a471281e700aa136c409875b1bb2028c0d582bb057e0854725873104c24ab486f83fd1bb5015625f84bb097212f472e8e531caa396c4d9861b096900a634880f509c2204c3ad8dd9035606cc0a28dda800b000c0028d3b0052380c0bd81731cb2376c0b880cf00aa394c7288e570836007c07f8b2b1c4a034c6d481af0d41034e0148e0302e6376c0028d3b00aa000c0bd8e591cae05c4729801f01fe2cac712811d011e12ec0ee8069026202b40698f84826300a470181731bb6001469d800302f639640678e511cae05c4729841b01fe12ec1478e3d215e49b2069ce4d052e1a4496582d50fc102b6726869109b63fdc4094029815a001469d802901a6395a014c0ad0252001469d8e59030200a46ed40d381fe4a9427d800323a6033c13e8e531ca213bc92e40ad800a34ec00180ad1bb6060472c80cf1ca2034c0178023011211ec72b8e53083604c43b580f08263000c43780bf11e604167298e5d1ada441434583b681e3000c0698023011211ec729806d1cae12ec07f812d019e39447128ddb035a076c04781fb1922027c6d4943f20220f640788e4d052e1a4496582f505f2392c72e82d51ddd03c600180230112007c0678e511bb60a3c71e85c901e21f1c8d240f18a424b2482f40d38006033c7288e251bb606b47be80d308f6395c27780ff013e36a4029876b2359034e7be8e5b1bb6000c0678e51009e38940d681fb170e472c0448da9039e009c07885d91caa38f47be8e5119221724069816b02da039c218924f026228a2069c04f09f6146472984ef083610f481240cf88fa01644a3828f11d502b600280779a7601860908029803e5152002c1fb00ee05fc0c289531bb6396409084c91cb6001401485190b1605ac952837101ce38947f694531ca239542aa83911cad00a603b81fb02fe376c4a9802900c2029600f814480c3007c09081fb25f24e543c5402980ee07ec0c28e59099213bc0028e5b03be05fc6ed895301ee000c0f78d09254a13ec0308da9005206ac970854b0ae220cc40b84d91cad018604b818d20e60f92014d2a509f6394c01f8029210e3952014d2a50a1e34243768097024232448d989ab1d924a9427d812125f2394481287ff0eb6376472b400586ae00146d4807703f6061472c84c902fe376c4a981212882162c27d8e5309de00a43098e508053106c2468454800b01dc0fd817f1bb6254c0fa805b12a6048493382b28007033c06980030d6a02b471480a51b52041469d8005035600a40bf82b31bb60d3c02d84f6805302946d481051a76042472680291cb602b47148e5701da05240308e4a8293019c0ef84bd130604be3a88f5080c30eec0014005814a36a40848e4d0052396c72b84bd00c200143d04061814a36a403081050052396c0568e2903be000c07680d304060e5415940a58052396c0568e291cae12f4076808d09b2204c40888170eb61e7c097820501420004024803f018638f469d828f1c9a0c5c052412f8292376c0568e29025e034c0d581af0661052672b80291cb602b471484bd01da011c0da8143a79a0282056c0d301aa035c48780ac825f00a400186bb0abe0ef400140c182ea376a056cda9005211bc72d409fa79a3762030c1071c5204140768e0312a6248c3ce87510c0100a600180ed04e201847148513005239440568d3b0a3614243a9879f04060c2c0148e5100c202b428d8d3b0a121d343f8809f1c52000c72b80d3035e0fbc7128e55025e06a42a59270815b027c0308e29000604146d480ad035e06d47128ddb025e0d440a440ad8052394472b81051b520434726800304e2018471485131bb21d643b1878d103651cc72e8a5b077a06c470181511c49027e0d58e57013e34ec28d92a1015a36a204fc1ab005239440308e57021a04147268da91bb21d8c40d947307aa3972014c00304e2018471485131cae03b41bd8d3b021a041402c8e4d1b5202340148e59251a394c03684bb0286093c0608ddb039e011c285809f0eb2) (ReplayFast.packedGroup 6 0x41600284791a7603ec082404b80960292092c005019f35347cf404b800a033c7288e57009636a40e38e29038638940ed81ab01fe080c3ce87511f3e34ec3d0881b024a167c26c84bf1d7a3972092c005019e394472b804b1b52071c71481c31c4a076c0d580ff04061e743a88f9f1a761e8440d800302e252e472940cf809636a40e38e29038638940ed81ab000a395c07f82030f3a1d443008e57025e394c25d804b1b52071c7148005035603fc00180cf024a3962097c04b1b52016c0018149009636a40e38e29038638940ed80050356395c07f8203025e1e72068c4a700ef147426c404b809601da031c03f02a1012e0258e510356001400180cf1cb2027c72b80631c5206fc7ad8e2508f2394c00e84bb00c2380c28181e1023a00547678ce105e64a146b680d11211018e72b804b1ca2027c00180cf1cb202740d5800503f6169438181d300c6394c25d8125824a0184701412583ba248c28181250f31018e23c80628097012c04fc0f51cad012e0d580030096396403b81711cae394c25d809e80ef06ac0028d3b2542395a025c1ab0296380c03b804b02a30014077414b809606ac002815109f6140c2808e531cb605b40df814a82db134c0258437013a06ac0028c911c4a078408e80a10eb21d7c3c6879f0322248c2a58e29101e07241b6939e82a3012c0d5912b03560014765879f0812248c71281bf1c51052e7149017124503be69680ef1d5504c617980ea80ff34ec002807e824b1ff43be84550032056a082c4a706fa3952070c0ff000a400a063c0ff000a0ab205ecd3b000a3e42056c34b17823bf2031c0631f62025c0918979084618ec05681c313925352056c0631f6218ec00f85d680af106c3ff8f590fea20549368e3d051e39340808691122500a601094ab13e900863028452800b001472b400f87b205ba002c0570052394c25d8021000a38a40018c91024a085407080ad1a7602f4082800300ae00147148125042a02b405e80c70e620fcc648802101c20aec76a82e305c23934190800e824b00140f58e28815b015c0148e53097600840028e290006324410580e11a7603ec05681059e8a25bc6ed802300be05d426c8e511c06205420d816b1eb213ec22a40ad9922000c0028e290042015c10580e11a7603ec39883f30052394c25d806d05c63b5471e82db05c202b2070cb9b0e8503462688e54815b39347918e4a80af00840028e29038e376c02b8d3b008200a4a008e5280af00840028e29038e376c0e08e25022e072c0d580291ca612ec64880ad00ae380c0bb8e590b2e166c72d870b0a0e26b42aa84a91ca902b601080051c5200a42038e2907e6007c72984bb1c9a040434880ad1cba35b45c285fb0fc61f3c421860d0b7a183a056c1c1038e39340808ddb1c4a045c0d58ebd1cb6078c0564057800a38a40f4802100a6071c6ed81c11c4a045c0e581ab0052394c25d80031922015c067876b0b2e166c728816f1cb61c2c20d80bf03c604140688e4d020202b2068c2e10d29015e01091cb000a38a442c81e9039600a472984bb1cb2015c27d8bf108fe03844018f59105e205466d8e4d051e034429c40e19ca6507427940d1812a000c64880f3092a0dfc3978933016e0eb472e4057800a38a40f4816f0042001471491cb1cb221640148e53192211fc05f947f0b32396c27f8ba68053008404a80051c52000c64880292396014c23c847b003e39640688ddb02ee380c0f480570382072c37e80e102de05ac21880bf006e2e9c092904909a6166433c870b101e12a42b141259cb6157c2ce8bb30e4a15b45e940e18dfa000c64893d517e2149c231851f0a46052c7d9859d0e5a48444c4893304aa297c72e4057803e014c8e580b91d821bf44d383d90bd900a601080051c5200a46ed8f450c7e071c0018c9103d63b52014cd3b0052394407d80051c5205d40c18e031cb2146494e92a5006e389402b904928a61d8472d8e551cba15549388b832251015e0028e291a7605d470181e90306396428c80291ca2015c010809508ca0306488829c80af4a947128ec5203639542698e5b0aaa14aa014c021000a38a40018c91084600a46ed81750306380c72c81e90a3211dc946816f254a10c49838ec524fa396c71285651cba39542aa80bf0d162e047848b748053108c0e38f4509563b540f48d7108ee113c12e81448043001471481eb00ae00a40108e51000a38a400180c101c20c1420383f102da0852070c0211ca200a402b80c11c06001471480031922033c69d81751bb60c1420383f1003e085407083cb25f23f2c01a81250d4604c41e140c19c06001471480031922500c1828407003e08540a886e71a0605b406792f9018234ea0b6c01d1171054600180051c52101c10a81ab0702380c0a88e591ae205dc69d8ddb1eb6038423c8e251ca6140c4a14151800600147148407042a0f2c648801f060a033c2cd8d3b0e1605d43518ddb01c24be4818803502630b4c9a1405780ae001471481e902de4a949fb800307b20baa02bc0051c5207a40108e510006015c0b48f370046376c09885191cb2060c0a4c97d1a7504c66d480051c5207a402b8f371bb6011c6848e25036600a427d8e5302624a1472a4131800a38a400181e902d200bc182840712222f7c37287250755015e27d8029004239446d480051c521bb41ad80571bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x376c00284a71b5206140c88e531cae006407a81b5036638a47128eb31a7616343a680111c06131c01bc5971cb50046094929c801702846d48011008e06ac0058e25006e396c0f1804b1bb6045c72c800522421dcc3bd877d1062347c7018e570f0a14ec71484fb02a1011e02a80a11b52011c01b8e5b0016389472c8005094e395c728805d0a7613ec067405d897a012c6ed8117000a20ac414882d0eea1df440a91211a3e13640d68e03020238a481b8e4c80ab02846d480371cb639640258ddb1ca613fc2538e571ca234d4a599418808f00dc72d80551cad00de01b80a11b52012c6ed804f002100de0258ddb001638940508da9000a017471480470f221d443bb801100060e7c01b804b1bb6002c7128117014236a400291210356018c0978d3a80c7026c02987430556126c4978ed6808f000c1cf80370a96012c6ed800b1c4a045c04d8005032a064c06481e10356380c479830507b639747268ec11cae34ec34788d2806f002c71280a11b5239640258ddb000a000c2538e51009e0174714839f03da011c7618edd006e394c72b94190fe61ff4a0f8d351c0613ec0b5405d822e06b491a8fc0808f18440258ddb014236a42538e51009e370c0058e25022e026c002800305e60ad4725804702761dcc3d98063054e085c10d82bb11e638f4a0b929a808f012c6ed800b1c4a06b471480a11b5206ac04d849d008e1ae4497830100a6017414a4047a1820c1424387430529002e0508da90136000c72b800b1cb6133c0f980eb05e6011c0d5929f004602e415d88f3060a397472684bf06d5011e72b8e59014236a40058e5b099e129c728804b1bb6013c0f98003013603ac00280471c06045489087730ef61ecc3fe87fb283e394c4d984390036018e30882f3056a0aa472540478016396c267809b000604a41f2903e8017395c0508da91cb2012c6ed800500c601d40e08e2903be03fc101879d0f02347c70181ef001600462538e50801703fc00281df04061e7441687770f32026c245804b1bb6000c445800b0022011c09880c280eb018c00289ba80c702846d48e5700aa014c72c84bd0136012c6ed8005000606ac2538e51009e018c26c88151eb21e043fb882d1a36347c21c843f0a7e394c7018419029a133403a89350801018e72b8e59035601540258ddb097a001407f8e2900c6380c2808567024d015669d80fb00a903860da80188143012c6ed81bb0031018ea0d90d31d810166269842b0946026c0258ddb0006412402c812503e607b43cd8e251c521e3c7e040598b76247422f40558096376c69d8041000a395c25e840a808f395400284cd1ca613fc29d40198096376c0238005003203bc69d40199cae0064031805500b2028423c90e716ea12947d88e6d051e1a4472640a19cae394c25d80f50096376c023814280c7012c6ed80471cae395407a80a10ec6206c25c84d88033395c72880050096376c6ec875d0eee03d489080190d41015672b80f50096376c023800500aa39446ec86a10eba006417240558d12395c0258ddb008e018c72a84b900a9018e3448e570096376c02380631cb612f402a4063835e395c00180631c5203840a58d3a80c706bc001839f00c634ec23c939921cd06be3448e570096376c0238e53097601520d4c5111cb6061c449877e832311dc76241878096376c00284fb0a32530c701418589f6026c0028003030a11dc23e8e531a76395c69684bb0e9a1ff422c8d6d09a2064410e8e28830b13ec0258ddb000a061ca4685191cb6380c0f28d270efe3b2c3ad87531a5a34ec7598184830f395c0c381491a7506460258ddb036a03820c3ce530976061a0c6c08d0096376c0028003022a07947a68d2705e61dfc5b6875b030b48dc714416189f6141c9528e02829301640018088819f000c0678149029701644be4149819e108c72b804b1bb6001469d804101f6052423680e7096e233c0a541499cae34ec07d804b1bb60104002800308ee01ec3a687530eae00743be879f103605240a584b7097e03ac4fd8e5c8297007400184df19b61a2c72681611cb9052672c804b1bb6049472d859f1a3e07a470141258096376c00281f703da07cc7018e291c4a06b449140cf9cae012c6ed80051ca2052409281d9029634ec7cf80fb0ea61e7c06784bd1cb6165c0f98e291c4a06b410140cf800a395c0678d3a8297039c001847b19b104960a48e511cae052c2cb859b1cb612f40928d3b08f615248be84708297395c71481490096376c72880050296396c25e81df024a34ec23d90190307472c6d44181835636da0a5c1491ca2395c00284d30296380c0c08d3b02e23954a46854713d202fc437418188f6406a0b8cf9f1f0e14320a5c4d31cae38a407f804b1bb63944027800300d2077469e81ad1c4a366407582f302da052c72a416d89a6514c4d9855b2916164a0a5c09309723aa20a4c04b1bb639440278e571cb20524701811502da38a42cf81dd09a61e140d68e2503e61694392814a82db05247018e59000a05b40f68e5b0a0227720b6c1491c063964002800313ba22c428086fd1cb627a42cc80f31a260f8c9df89e0829305240a8c1e9000a05bc27c80bf13d105267288e570096376c027859f09a607dc0a485a50e061c940e8814b8b26152c2ad91c91ca90526714804b1bb6001495289bb035a3892097cf9f1cad) (ReplayFast.packedGroup 6 0x1ffc401880b1d96124492184091cb6389404b88f3077e4612010ce5b0a06165c72c401580b236a401b801500ce472c69d4015802a395c07f800b1caa130c0ef80930096376c0028021036e3fe2010c0591b52011c728805f006e025400a8e5701fe002c72a84c303be001464880531c06015401080631cba0be417e8e4d1c9601b493086890356137499b82028043394c0058e55083e1d447ac8e5701fe012c6ed800501f200848568d3a80c7108c7f093070dd217a428f892f0d79015602c8da9008e394402f8095002a395c07f81df0ad6002c72a804b1bb60014001879d102a080c1038eb5035606b418c80b91c4a393416882dd02524b840ae91d50ab9014e00a8e5701fe077c0258ddb000a015472680630d1201b472e80530f021e7492640538096376c08a80471ca200dc00a800500a501b617980591b52011c728800319220bf472582d109560ffc1a340638096376c08a80471ca200dc02c8da9002a395c07f800b1caa130c0ef800509ba205440c88170f0220f43cf93f502b2347c9218203040e13ec1c08e591ca606ac1f990891546498426a8bdf0bb639748c2870d0ca901560258ddb022a011c7288037002a395c07f800b1caa130c0ef8093000a059472e85ef09ba20543c08053a7ea490c27d82cf1ca5011e02c8da9002a395c0058e550986077c00281711a7610dc07f84d9102e1e7c0c08202806f005472b80ff00163954261804b1bb600dc728804f083a495a01bc0371ca601646d481051cad00de02c8da9002a395c07f800b1caa107c0298e51008e396427f80f91eb200da029c00b1caa107c00a8e5701fe130c002817109b234ec40a80211eb203e2023c0591b52395c07f847d017a00de40a80d0804313ec00a856b009613fc0b0850700aa396200ac00b1caa005425c8e56802b005472c800b1caa012c6ed80051cae016407f8da9004234ec020817119ba39443ab881b01a1008672b80031cb601646d4809511e6397407f80211ca6002c72a841f0d1644147ac88151a9d0086001809511e639740fc800b1caa134c01080eb123a0bcc1828e4b1c9a51cc3478819049220f47288657084611e480e40218016000c75e81f9123a461200ac0050096376c72d80631a76010407b807b0eae206c3a6878d002a394c72b80591b52008470181dd006e01d2010ce5b00a601646d4805f012a395c010804716d60054729800b1caa130420f80050096376c0318d3b008203dc03d874d0ffa115c36a8757103601b429a8093000632440fb807503b6144c7128129220623cc1cd8e5d084e178c01d82170e66046408d881f09d101d604a800b1caa130420f87fd08ae01b4049800310820bcc07584d71cba192426d406380a600840a44059809603846ed40539ca200840058e55002a394c260804b1bb6001472b80ff02e2136469d88130eb648dc0c14047802a394c0058e550096376c27d8515283a01fc70140218096376c0238e51009e002c72a80151ca6107c26080050a8e395c07f84d9102a3d643fb845b087634cc01040478016395400a8e53083e13040258ddb000a000c23e8e571a7603fc020807b003a1d343fe845711e635b201bc1f31f82389200ac511019d002e0258ddb006e38a400580e11b51002e72b80471ca2002c0028003002a01d43a68f9f1a76014c3b540159cae00dc71480591cb612f400a8e5301fe002c76284d908f6031c69d4059802a394c01b8e291cae03fc005804b1bb65234288806308f6389469d88790a960162031c51103e605b200ac0371c52395c0258ddb000a0054712808f03b606b40508063013e026c00182f303f203aa050c4bb00da03fc7fc401580c612a40058c91002a07142ca870a802b027c001809b00c607cc07582f30ab6395c25d80371c5203fc002941b1c06077400a84fb07d2164a031ce57008e394425d80371c5203fc0258ddb000a396c03181df040613640d688151c4a3d640b08d34813f395c25d80371c5203fc0258ddb000a133c24b8e5b00c6077c10184d9035606b44088e25098e4b84701407f9d9a4fd2031c0471ca2002c002879d0f321d4403a8f9f1a76018c729847b1d89018e3cc8075000a011c728879d0ea23e7c69d8f591cb600dc714800b009634d40b084c700ab03c470140378136395c02a80371ca613340604037800a011c72880551a763e7c3ab881b0e9a1ff43a880fb00ce018c005845b00fe380c00881e91c4a023c04f81e3006d027e25d809b00061da417980eb09a23974324891280ff002c0318057000a011c72880551a763e7c3a6877d248600da02bc04b1bb6044c08a80d280ab01546d480471ca2002c04d800300a6022423d8e53083612ec02b84571ada134410e405d80ba3942031c0471ca2001403a874d1f3e018c69d407589f6011c728800b0ffa1df469a8e530a22061c72d406389f601546d480471ca2002c8e5847b1ca6017602b8d3480ab011c728805509f601747298e5701ea34d425d8eac80bb027c00580550a32380c2888e5b099a13ec0258ddb00ba06cc7128e57097a063202ec0550096376c0238e51009e06a400540558096376c02a8e250366006202ac00b0022380c2cb8e5b03ca012c6ed811500d202340238e51009e00140018e5701ea015425e8e53099a3b145b6847b05e63c7c03f40558976490c2838787100e4092023c00b0096)) (q (ReplayFast.packedGroup 6 0x425c09440c181e6023a033c08d012204aa02cc06719fe023c02c896680cf023c05f8111122e023c046809100ce238c07c893d01821f0411482ca80cf023c079808b01ea019c49e40f580e2023e04780f481ff007c46e408f811e0464476408f811e22ba07cc08d01224b5a047c12901fe25ec047808d012207fc09c80f922b606f43cb834522d204b499a804f124104b632d892a82573ef498f40ff81fe233207ac0f5126d04a600f890a824b007c48a4119879225ec31f90ee81ff03fc4bd4117863a096207cc08d012203e2088c01f120904162a387290e6903fe1e587290d7e055445a896681f342649e9923e81eb25ec07a889f11d903d675b854704020234048890b115e03d4466813922b633fc4b340f59d6e151c100890b0e620f448778631215625c44b3808d0122423a078cc55189a1a3c62b40ef828a03b62f680e1989e1c2a069c0b70289008e4e280231435034600f8ac8819f034430480cf14610346068837302ae2f6a068c6050c0e0dcc067c157159d00ce019837925da01c46bc4029805227e44f78609178903261c7842f1159018e03181c11579031e1eb82c8818b3ee442c93fb0a8e0a4c1d192f28187007c1d940c1868a08a498f40bd937a02e635f8729279500be13483df005d02c6a078d2324c902be322938706961b4c44a889d0fa6216c43987ef1dfa1854210811b07ee06dc3bc40a98c062dd2052c6cd2195018e0f38062814300fc077401187ae004204fc61101e5026e971845c813308340884097848e08d201ec67100790256319813e8127021c5ee4089879622d48558b6e80ff0f2c434867f234501ee57c865b00ef02fc5bb40758e524bba036c34d00cf295c2a7405f87920b62017c03909f9006636e862f19ea0062007c00f047e0c74166802f03760da2017c7d30fce06e491f400f847e1f043e183450fd62a3c1b4400b801615ec39282d701e6019c017805f001e007c0058c070cf615ec4028d9d07d603ac8b7890f0216356c6f58cf11bce3514a4b4067801e007c1ef83e70765017e00f8145005f0f84005400f882615ec2a38d9d261e088c119400ba2de36742bd8725005e017c10781bf28861584359800b0756003a02fc0a5005d00ce05f92ec805f0f9c392803300ce15ec0f5806d01aa035c076820f0216041c9878169005e0e4c259402f80be100c3599443077e3d0c2bd84030d661574a29947d07be007c1d9854b06aa00bc6ad808d1bce37846f18dbd1bd637946f684bf05ea0794207406d83d60f7c6ce857b00da08742689295042901b60f583e900d9019e1ef8d9d021e417c0f58911060a019c036c4030d66067a033c3c90af61c942688e9f0ab9018e0e08ad680bf0e4c340405780ae298a02ec3cb21dd01661ec839880ab4a442e9404f80aa01648b78361259245b402786350e5a031202cd3b500ba4dc402786350e5a017c02c8c0f271a02e202fc05d00aa1cb4964804f0c6a4dc425884cf1efd017602a92c9009e18d402e804b104d017631a872d1eaa1a7a02dc2830b8901566a58999021e18d436081eb106d013e39690df009e043c396834d03d60f8a027c72d069a4b244cc9485068623ca025c72d0067012c0198637093e113444785c30c4e11840d280a90ab100ce01986370096013c02a8358809f06840278e4480b3042497440578a662c8a02ac63700965244113855b009e1c2c24b809b0afa062a027c7070d5e0f0a025c04b093e18dc02783b90ab61c2c3618226809f18dc025849f092e0264027857d133a1212027c55f044e1ab48d0404b8c6e12c40198637009646fc6b9863700961c2c0848d68809718dc25886ad1e1e00cc31b8f8d1ae500ce31b83c90096013c335872d066e00cc17882e9015e337c34d4033809e18dc1e4872d186e0bec025803305aa12c2019c337079200cc31b82ed015e23cc34d405387920bc412d80b5055e00ea027c04b092e026c0fc832b0909012e8bf804b261e45fc2ae84f529b602d41ae404b87da007c1134047a8824e440cb403799f2503a017cd5b1791008e09c8aa08043016c09181c3028100662d985d12112305200acae30829004605882ec801f2424005c3130805001606a83072959000e00280031a76012c6ed80411cae03ec03d87571036002c03b40038006003c23c8148801f003c72c8e57001639540258ddb000a3944027841d08721fcc3fc87f1105e15cc30880f30a7d003e00180151c52002c23d8eb3239612ba001c0031ca6002c72a804b1bb6001472b941d100e1d5c0078d3b0082343a007c00b1caa000c729941d100620bc3ff880b083e1304002800f1cb214f41d780f2801f005471480031ca6395c759805c8007004427d80151c5200840f4804b00064a74017812d0256003c099401189f600547148021001639540258ddb000a06ac0118d3b0082006402b80111c4a165c72d8e5703c6155407d93508033396427d80151c5200840f4801902de13e453c40199ca6396427f8e5b004606ac00a8e291922166400c80470901008e0d584fb002a38a401081e91ca6002c0018c9102de4a940b584311c4a008c04488590ac600dc72c84ff1cb6166423f8019008f51fc6d44037802a38a40058e55000a165c72d8555017e27b2010ce53002a38a470180370a0e008201bce0300163954729941d0096376c08a800b1caa107c26080050006) (q (ReplayFast.packedGroup 6 0x1dc02e8a2680b704f403b8729265a022403b8abb0e5200bc35f805b16de429c046923d13a102360d58cef14ba003c0b5405b80ee1b7439486f7221a00bc736805b231d02265b8807b811201ec5bc408982ca058203dc07b0112007c0548a5480f701ec1a58089005e01dc054931b011a29945ba92291aee22543e98365036e017450240a9805e02bc03b408d805e01dc35f8727256e438c1e5804b124d022603d808d01122dbc054801f07020aec4e891b702e22ac2046c08916de007c01780770d7e180c5ba89d102da4bc473a889503fe1f4c990808c82db01dc0448b6f0c062dd44e88727005e19042ef8699062a0fd42c787e8811b391450740898d9e013c5ba86471d0a2cc403b931b005f01dc0178b750e1243aa017c01f030e00bc044816d005e2a7c046802f1562171c563934b063a18fc52a40898c622b42017c16d0c7e171c119802f14ee023419a870100ee1afc0c18b75001e022451541838e1243ac03b402f811a1c04017818503062bca0c2c08d005e18dc5ba8631166e19142d5863f14ca0d2c36993210fae1f4442a8e95103a18549c084e30aa2122c2b58864805f01dc384802f21d62dd2017c63f030a239c3188a750b5619140c38a5d069600ba0c3c7010305061638080770d7e08fc0078f0d0306022450c4183a65a01da0c0c23f1b8905c603b8a6f15f208fc8868f2702ae2daa017d3870bd605c444a889d048208ec3e987ef114600ba0b8d3871722442a046c709236e2dd403b93a5011a18ec5b790f30c062e320b6c63b16dd04c69d28076811b05b41008077274a0ec48db91911dca2dd4362808d0c762dbc57e85c101522e4c53990b7026105b61d3807796ee01dc079416b80962dd203bc16b16de2ddc03b807082d72ddc05f804f02d62dd40b6831d16ee007c57c8495046e3ffc55d416d96ee007c0b58af916ea01cc24a823704a6295453b85eb0d1a3ffa0b5c13d0c5e1b043c441658796339c1194131912e43c2094c073177a4fc41194073817e059403981290e4a03cc06383df081a263c3788131018600a4a1f80cf18c504c6646869c80e703cc0b2816b017e03cc09483df003e01cc2c28b0514fa2eec566831d0de204a4098803282d71b04317855682cb02fc0a6800b0cda03cc9b38161801622a2009d29b0742004a09cd2f11e02132c1a587ef0fb21d241fa83f7263e3b8c07e81df027104f6039813d0cb62d2209ec0bf00e502be1e490ee80e72cc40398b49015e4a2c082c6b11b8d01ce03980af815e2d240388b40815f02bc9fd8b42815f02bc5a38603168102be4f5804f1682299c00f8ab302c22d2409e8b430b521cb449c933515ea44349908b3d0fae1f442a2884d167e14dc00584371662041441193290a8e1c2419d81ed0d6a066c0574161968204f43028b42827b05845a4813d01e5058636e9329166102be1b7838c805f00bc057415d805e1cf20acc02f259505560178ff882a300bc32c4051805e01420a5c02f27650526017822e828700bc12b4141805e1cda09fc02f270504e6017920e826700bc8dc412d805e3d32095c02f0edd033601780cc824b00bc43d4119805e3c8207cc0f91965022e5da808b023204945fb93f116e904965da83d30c6e2ed40458119009e08cc9f8899719e61c8c7bb8a35121226441cb836111dd046608c812502530f4c07941258b0a2f9a08cc6c10c76013c2ab8a3281172ed40458b27023218245d54119976a04645d9408b976a0464094812b17022d54092936725c62fcc5e28643178a2fcc2d7808b10b618542458cd08117022c546412582322a345aa812517d20f9c9638b1a82572ed40948125025604b41f3860901e601cc5a78b15063a181c5f28131a916098c097d03b26c504b6092823316660c7405f8495070a2bea095ca710c1201cc544412987be2ed2092c01f02322b7c55f801f0c12181c56c92e315b504669f882330c7643bc1e588a880e7111c03941118222132c25e8e7e822339f425f8e8281ff03fc16082c3193503fe64182bf190903e62198c4e81eb4e5c0a240c19d8e0dd47f940919ab602fc2f6408f811e39c43488e78811f1a2c3468e6e811b023404783a723060ccc048885923950246048895104560a14173409182162164475408f8e5643da046c3a723060ccc187406d86063a2c1e64067949a292c3228a5080b31b448f5402f811e02fc060808f00ce181c4b6808d012200bc20692e311d100be0178091011a03045be8902805f023c02c806d005e024424a8237011a019c44a80c125e219043468d7b1ffe03fa048c08d00ce023c036802f0c0e25b43048895018223d4206940f26462692046c06700b200bc045c7e7269901b6033802f0fce030402c80f512422df49a688de80cf019c0458067009e24aa033c02f112a21fc3f3808f00b23a3c29a80671e0215ac1fb81fb0b3d019e04780c1011a25b4302809100ce0f4c4d2406780b203041f9806d018203e403383d3120503e606083d30249019e047806709290246047808d12da1814060801f133e2b4c5be928711fa019e11b8066811b023c01787dd018202344da801f29162b4c1319362811b030431685752792240c09280f9009e2692045c08f00e22482017c0c1011602340488967009e00ba048c585011d023608887bf00b2023404888ed2132013c4ba41118f7e0234048896711da) (ReplayFast.packedGroup 6 0x9c36086bf0d8601b40028293008e016c0a28091188e306c0bc88ad015d016e03680050526011c01387050d8601dc60f805b254a307403d80e280b70014149828700ee308c0368047004e1aac35487070dfe1b0ca3681d325fa016c0848c1d0b46020447985f881031b0435f86c3209230b42f08bc5174202fc2d68157163901de0d5806d000a011c146802700ee31bc040805b18b6020c636808901f631ea044c11d03c23fac83140838d861c1403d40818e0e311c0e88175254a316a03bc06d000a011c013870702f205fc03b81d1254a311203bc06d000a011c0bc80f7051a009c38286c300b63174831874d0f1a01dc03dc123038623c203bc1ab0e0e1b0c9cb8c590226063a02dc7070d864a9413740478d7e27a414386c10d561aa438280bf01e63f7c1a0833f005217e41ee8310800b01b435f8c75000a07640238c2901ee01244f48f51017e1d4c02b879f0356080a024cc2918ea1c1c37f87050d86016c0bf81ef01c2048407a4047804e1aac3548289051e000c6438049195a17842fe89e30d821c1c35f8bc5174223fc05f8cb300ae011c23e8c631956055c2e48b1c80931bfc23d84e51965001635f806d004e001403b806f021a0a240018049178a020c03d4049804e01b4002807700de1b0435586ff0e0a02fc079816f255e318c6868049019d01de36086ff0d7e27a401480f306860f8a002c06d0d7e31d40138005185201bc07b89e9010202fc3a9816f00ae1e7c63181ab1245001600286ab0d520a249ed8d0c80df31d438386ff0e0a30a402d817f00de0382036c6ab0d52043c03681eb00f601dc2ed8465195a17f44428281051213446438c29196222946574077821e01b435f81eb00ee03cc03d84b7178a020c00182810512321c61491571961020e2f085df195a135465b407b860a03aa03bc6ab0e0a4abc35f810f0d821aa437f80eb009233d4019406d821e1aac35786ff0d7e1c1420880c300ee01ec957808300d901ee14380770d561aa4104807b000a17f4232890880f71afc20880c307ce1afc03d8bc5050e01dc104841101860e04149828d01b2035c0448c230bc2177c0548c35133a14c206bcc810bc2177c64480d7191d022607d8ceb0e9a1d5c79e881b0111036664b85e10bbe32f466480d7860e1354343408989b212dc06584bf133a14c49168c9880f71afc20880bf018501de208810f20b501b6484804903fa0d1a024c0e701ae0f8a013c02707b2012202dc05b18c5009e03b8049067e0a1c00e802700da30a41408c87008601ec1ee8f9880f7176c27d846b195a0e2c6584077804e1aac354808900921abc383807710d20cb203bc0490dfe082c2c185a280db012419f80270d560a24149936f27d6015c8e5934480af1b0438386ff0d7e1c1436180ee809301ec7ef802700921bfc02b866501e5015e013807b00920cdc1a1801d065e1aac98687052792036464386890bb613ec18a86c10d7e1b0c02b807715ca182c60488510da61df479e9045122201b48e88c6318ea4fd405640778d7e1b0c03b8ab881b3009c355828126de00ba03bc0770d7e2a1484a8b0c80ef1afc3618aad15e21b4c67b91ea809301dc20b8d07004e176c27d86ab000a0d1c0868109005e119c9b78287050232c46148c41190e32b4024838a800b1aac354800480ef01ec01387070dfe1afc38286c3293203640f581f103ea07e49288467018631d463189d102e6341403b40d9865233b42c883f080f701ec07380d90dfe24440fc85a2815f1b0435f86c30122311203dc0270d561aa403d80db000b03a4002407b804e1aac35487070d8601ec087827b042a3dac075808988d617f203dc6ff0b4a168c013827b0d561aa428885fc80ef0514070405b985205e463a40279a620074013805b133a03740b0925080b7009c03d810d00b61bfc35f8293015e32b400185e1178a0f8c079402781ca01ec086805b0d821c1c37f86bf0e0a1b0c1498089004e01840b1807701d9009e35486ff0e0a1ab42c192510a5a1dac23d80270af102360a68961005d022635486af235101ee1a0805b0d7e01ec00e8bc513d2022411b829b1fbe023461180430262051c4ce816189aa36ea0a3c0e702ce317c488817918e104c627d86ad1926232464b80fb0eca32542688b73133902361a0805b0d7e01ec00e8bc513d2022411b829b1fbe0e3c04640af8a3214a2054cc2d09aa30d2046c6bf00f62f142ef85e1068600740468cc311e64942046c6ff0e0a1a5c02d83410d7e01ec00e8bc513d2022411b829b1fbe0d0c26a83e481130cdc0448fdf051a308464085e10bbe322464784d5133a059c62e817903d631ba044c4fb0d821c1c37f87050d860a6c614800309e217847578cad01f22404070407b80b60d041a186bf066e1b0438386ff0e0a1b0c6dd801d017e03cc0618559053613c475780e111aa17b2036c6c10d7e2d748f58c0880b70a1c1a0828906061b0435787070dfe1afc38286c31852007402d827f004a00d40a380e10bda01dc631817513d201cc03640778e0e05a468480e70e39016e143833705121afc6148281190e010c1a1805b09f609d405f8bc500ee059c28c8cad0bba32dc1da8cb1195e03ec3b240778d7e02fc4f4801d0d5e1c1c37f87050d86318c0ba817901c231d40a281eb037e0f8c8d1405b803a2562017c01f00f62dc4098805b005e)))) (q (q (ReplayFast.packedGroup 6 0x1b0437f86bf0e0a008434c8885007e11f42a0859700520114024868d0082010c63b4049800a1b0435f8c611942033c023c5dd1789010602280070082318c6328c670516124c62f40418d7e1b0401480cf00822f142ee8cb8808b000c0038005195233246358cb718fe330c08084bb03ba0a2ca358c988087001c63d8c7918ea12ec20d85dd052201bc66a404180d21a3417c80fd03ba054465e84bf02b100fe0018885000a1c1437f86990d821afc34e40218026001c382847b251a52342564013807e230c00180070d561aa437f80410042494400985f908d6097c2d1827b04f20a2c48480568027004c38290e7095901060018005000e11ec6508cc318ca330465e81110d1a0be403481e502b100fe001845124a2221401f8ccd18d2332c28385dd174100fe003845124a2008423e86ff0b4600fc0018005196e318c65a8cb11956327417c81e502020542010c6bf0a91000e00380030522008400180050d821aac35486ff0d7e1c1434f80410bfa00ca020c28b000d00860178021000e11e402180050dfe1c1434f86bf00822f3c64286911915010e00286ff0e0a1a7c0108c9f19761a44a6640418d821afc2e48bbc804f071c25a40218006009c0108df0807f001c7598007000a1b0435586a90dfe1afc382847b0d3e0d8c01940218042000c29a80bf21a63f7a010c0070042042c32087050ad607b401f874b01e60c444aa403f8006009e03986c10d8616b45df4021805e0084003801d010e23ca010c6ff0b45004e00386c1296d000e0178005193a32c40808013000e1b0435f8691004211ec23e8cad195612ec24984df000620541428f59190e116c2e485db00ee3012010c01d000e1bfc2d2859d021623ca003c00700270014a64400780f2001c032806d0026008434886c10dfe1afc63d817f0d1a27a4039808309ca3a644fb4021802601e4003806d0d821b0c024869118aa051425080c0802734c40098027192e01e4032806d0bb6016c01f802118a900fe00294af0d821b0c0a280c10356071c15d80811885009e003869100d9008636086bf0d8601040238381018608442f64007800a004c14e808d0d7e1b0c569800500ca52bc03680130d82008417b808907e60e9419281a30f960d2c3a88f6320c601f40038041008a52f41b386d70fa21f541c38f8118de311c63b814503ae0302010c005295e325c63880211fbe0e3c62f817913cd00861f9802100fa1d543ab87cd1036009c19240218d821b0c020803f0086312c61d8c81028a008468280c0811b01e4202807901133f7c05f94cc810300fc8928d2a80f30014009829c80cb01e40328535299a01cc5e88e9900261b0435586a90d7e190403dc5f9006501960328489005d01e6036869118610196618806d0d221c1c002870500f230c4036810100923064032807b0026308c17b83230f921d6c3e7881b15060bb4a1380a328e612e476c8c35185e176c941407b8d820aec15f8261184901e603c8c31094e30bc25c806d0026308c17b8691284d01e6253804900ca1b0438286c3057609cc618806d0d2203cca66404980260122036c005184e52bc009802f00f201b409a82990d7e27a403986c31386001464e86c10d5608dc01485ad017e4dbc58989c10bfd01b60028c27295e01e436086bf0d8631340368091000a30fc0d580a080db001461394af000a313403c86c10d7e1b0c0488005189a0104036874f0eea06ac03d8c61022a04ea03dc005193a49ac0028c9d010251b203cc06d0e9e1d6c0028c9d00f231340bf817518e63184935807b0103041c064407b800a313436087070d7e1b0c0ea809080f300143618145035601e48938c3e80f31b0c0a28005272a071c0908c7302f23182036c0050d821b0c8318d2b00fa321461f8041189a327406980c080b7004c0028c31192e329464594af02be52fa013c0cb09b5004e6988027000a004c1418c9c804f009c0028013184e32942ed8c8519d61d5414f883b0111009e0028013184e329401780fb0bb61c1c382868b195217cc6508483004e0a0c6428ceb00861d3c77a875b1946129c61f82f100da016c051406d8c420c22013c005193a004e2ed806d00261a343488cc90be632f40178483000a52bc03d804320c63bd43a78cc50eb6129ca5d401380da176c00982f9004e0a0c0448005295e176c42888430ffa1d5c03e9063001201ec64788630be63222013c01305f2176c036827b04f232c40138cb710a2210c2f987fd0eae32b4671800910c5004e2ed806d04ee09ec13c86c315a60014a5786c100f201ec040829f004e214c42187cb0eae0c8c6718d2b057601040094027803a176c35486ff0e0a1834307807301e602340a68cf51212264401384e50ad622445004081800a52bc35f80810113183c30680838d8616b2040c8530f960c941f980c280f7322c1418cb080f3010c83d91ff0eaa08fc2c3406d805e09ec3618c310d222b4c2ed82630d8201e403680731e3601ec59086f3046221f203dc3991fbe30a2036cc3318621a4400286c10e0e1afc38286c30c1e301442887fd18520a0c610806d17d611dc1788c2d094e518461740798d7e14d49bd893e80ef1aac3828073017e03cc03c8d9280df1724637406d98421724615405b800a03fc61f8c39057a30f2024c0050531011e17b8d0b20f5001601794990009009e024806e800b) (ReplayFast.packedGroup 6 0x1c3948029005e1c3c411891f150e261c951402980524c82026c5c7162d01260098b14808f00dc53d4045800e0084318805c808703f40a5403f8a8e262201bc0b9000d004e32d8007800600fc01b80f3008600dc00f803d000e2d4c5f3899315ba004c545823f017e2c64045933f1ffe17ac7939369062e0c6c0f285010996052a009c007132a00840558007007a2f9c0388036800f00dc01e801f008602fc3048607169e2c5456c808b17ca1b341a585bb000e2a2418e934d025e47ac3f487e504c6190444087df1d2a42cc37982a517a9001e01b80bf0086022c3868013046e00f400f803700e62ed402280370d8e02fc3048b1515b2001c98f4045806e00f40218609169d010e01b80f3000634fc0104041a5de008201bc003006e2fdc01fc6371c8a008201bc997004200dc5f480390c7600fc9598041088a24bc8ba807e808300fc010803717d24acc01c80410d7216dc2dc807e808300dc8918be8807f00dc5f4803da6ce00ba01bc02f008e00dc38080210796010c3df8997007a3c5ca67803f24222a34234809d016601045aa909913ae0a84497837707ca1c52020c003006e1c044ed8020807f008401e803f24222a3201fc047006e1c0401e94cf006e1c04010803d1e2e011c02187bf132e16245aa8603096a2f1404e94930542426201ec047006e00841e5899708921104301892f178a00f402680570bea0efc01f86411aa2129c0208580807f000c01f8449008e180c5e28997088224bc0108049151a013402b85f512362f64368803d0e2222743f780450132162202bc5bb00420f2c1e1903d033a4384212404d8086212402384370c062f140248a8d007a00844cb8449088224bc01b87010796171c01f823704c2172ca4983770b4e19cc075889d01321fbc0224049807a16ec0108997079602dc00f8095078a4c5a023c0210086216c01f8bf3005a16ac3228615091608b2021c00300862a343f38021006e1c044ed8045a69a2d52021c7e700420f5c05b863f00860bb418a833307ea2d52021c63f004202dc017892d0fce00fc15082b1012e2fcc2d5947710ba212c25a863f004202dc4cb8437089211042e5803b046e06742f383cf1a0a0c549988b5480830f2c74e867f1de100fe5da8725006f000c01088b525de2fa2014c7d10fa63a543f38f010b420fda010c9df145a00dc01f8021247a0102010c021027a00a4581865b176500a6022804303fe00bc5d993fb0116007c91e8028808b010c0ff8bb3008a00bc2a3808b003e2b743878aa512964bca022c04317661ca491e932d1605010e0218bb3011600bc00f8a1314120114521804f0e1e3c1c51f8a1d030228e2022c08b005e4fec52086cf0042288c3238e84808702e45d94041817e2c0a01fc021144100de00f8aca805335dc56d4021804200a405f8a348067000c9e54029874e0086010801d146900860018ce9029a2eaa00ec02b005d00561c0814d168200541c0814d00e62efa00ac38101e61bc400a862d003a0c54010802904c616fc32085eb046e099a014c34b062a2e2c32e4021870203cc0a68021003e005400e831515c21cb41ce401d8d9a47ac3208084802b0e040a6801f004203cc366801523da47ac1fa87e70fd21f943e988810fbe3a5474780290c9600cc05281e5003900ce50a856705be2b6200ec6cd06963ffc77e9363014a511c1e3821902ee013408a801c80530e040a6801f002a0fd43f488811d1e1f7c3f387d30fca1b348f5864123da00840798a4713362ff4569940f069648f47ff813726c6029454883c7047a08e417f81e5003b345c0ae4015804203cc30880151d1e361c448913b10fa1a3417c81df099603f43ea80270cad00561c0814d003e1b3429a8015003a001c346831d11c2282c52c889d1dfa1fbc0db83f6803b0e040a68bba802b0c5400f8021070203cc0a6801517fa02c45694015870203cc18a801d003e1c3436686f1000e1a34470889d0fde0fdc0fd9265046e167c98f886d002a07cc5c48036804f211441e812b026601ac1c140218bb603cc36686f1003e00848f583f50c821fa43ef85df26c6021400a4021862a007c3038381029a3f645238ad306961b3401085df015a06dc3ed40218c0e1b348a791eb113a0c543f783f703fe3f644f94013842603ca003c7d10fa63a543f3898d0e21001607e81df0231000e00985350006008436181450dfe1c1401385a48007001c0178003000a1afc37f87050d36004c01484fb127e03c48b385351186359404380210d8200cc23f4029800e008400985350006001421980f918ae31440788291051631244308c4a8043001c017800308f2221400985350d521afc356802109f614bc219806118ae314c4aa80468043001c017800308f2221400287050dfe1a6400986bf127e2574464828b011d004e00180050dfe1c1434c8003000e1b0435586a90d7e004c0108cb3051601ea010c003000e11ec4428d308027004c00186c10d7e00842a48519110a1a72010c003000e1b0435586a90d7e1a742fc828b1965004e00180050dfe1c1434c802118d200146538003199a1b0435486bf0d5a1a340098cbf0a5e22142ee8bc5019e2912009c013004200a463e81ed000e042c35f801d0d8200ce26980eb0066000c35586a927d100a60018021199a00146538c6900d207740a48cc68043004c0018007000a)) (q (ReplayFast.packedGroup 6 0x8fc1a586d300b601aca23865d0fba191c43983230f9a15342b4405b81fa00d40ef834b02320334914879f112a225c10187d30fbe2d9a018c1df06961b4c26592f1112a225c3e988730fbe3bf48858173006100d62d4834b0da64da47808dcb22ba175411d8241112a077407e87d31dfa3da4018c1430f3a080a015cbd10c0600aa012c0350062009423a82b70c49000e02d800280bb01740014075817a000a039c83f000501c6945800280df4ee4001406da7f6000a033c7290005018e370800280c31b7c001405f8dba000a007c00f16b101660078b3c80a7003c09e404d801e2502025c00f16b5012600789ca808f003c4e6403f801e2ada01ec00f156900ee0078b648073003c54e4037801e29a2013c00f14d500862a38002800f001c50d401d800e26ea00dc0030e5235aa00cd10d0005005e0078bdf079611ca00aca11000f001c27d802f0006003c2a393fb0e52024c1c640118cb6000a003c0030ace1ca4003932d001e04f458089dd247a0342003c0030a861ca4003859c801f0074001400b80760052004c34b0da61f6a001c00b00121c04001863100310026001805f003e01c401f802100da04f40078009047e3c34031800300be002411f831d07ea1f9c42487d3005a0cf400b400f803601dc036813d007e008400f8071001e000c02f80110b6639b411b824b1e1a018c1ab806f0135006e001805f007e008400780490d9e191c0368e8502790046036938480070f2c03d8002801f0f2c0234003839a003c0cc819d077e009c6ae8003003618cc9c286190e2a0042013c061004200e4004800f077e18fc05b82ef096208dc25a848b009210dc8c5400f807a07349c28061007200241e5863f016e3bc400f81d500424bf425a84b11ba24be44d08027006e3494266800e807b08246824011802222f2003c577000d00ee0d08006806f154c1f2402b82522efa013c3cb00f1004e034815c801f1314496400b80ea002c31f8fa1001e0fb46ae400f80ea002c0098027027a18fc7d08009001e008415d807f00fa1914015803d006e018c369834b0bd64d2c0c4824104760bdc18f889904d60a8a01bc09707920d5c01b803b25860f0c03982a107f500de27a8036807706940d3863f00a600ec24b80b5096100f60138009001e24b4010400f93d6002e03f80270012017c03a800b00fa012c010804d07b204f418e800f0102019c496802f146e016401e408180fe009c004804d00be01d4025802107b204f418e823f001618c424f84351dce0ce4258843701aa02741d487c505421a94162404d80ea012c010807f004e002402f823f010218c4031804d1e1a04f2040cd5d00fa01d402580210c8a01fc2f5806280ff007c038407d80ea002c024402780ea18ec0178447096a009c3e38253093101ee31f804680f30d7c21640538c7e26a46768052801300245de40678012019a03bc009178901d60048a3480e700245d3407180122b52031c0091619017e0048a84809300245e9403d801228f2010c009179d0066004802d25de2ef200ac55f000d00260048071002a00244f580090b0a25a400c807300be03ca00ac0190b0a005405f8b04801303cc01e806300e6161453e8bbf12c600645a080bf160a03cc00a834b03560084782853500922eec18e934d0c0e47b400487e8809335bc0244071934e00ba031c01f00c600f42c2824c80c7027c56840278aee4b0c2a0859f21a6018a00dc5530f7202aa00bc63107960d2478b94cf07c9002636688811e0a1f7c1a280f30c223b8c1c381e50a02005c1fb87e70fca1fb43df8e9511c2132c013817702fa053c77e80090036087c2a684ed107215c2004c4cb05fe04947d687a90f5a1ec47a5875b0f4620cc42282a90ae2195c80785670a9a18243458857020616c400480a7048a0b1a013c4cb05fe14040f28076802f220478286cd0fbe0e1c28081e5288e3b8c1c080f30c2205ec01391eb01fa0bdc03a8d170ade005ca5e87a90f5a3b2c0ad8071023e1dc442b401782f614040f280170442056c42b87410efd009e4408f050d9a1f7c1c3817b0a02079477180f30c220bfc265802707ea1f9403bc0770ae220e43c08f631a2901de26582ff0a0207942a68857043e20243048d171f5a16c43d840758296159c0aa402789960bfc07e8027201d016e02d91fc80bf02dc158861f1b2202ac1a98251065224bc02f40038006031a037c003089501b600189da80cb000c45a40618006487202bc0031155013600187888093000c397404780063f2a022c00312d50106001848e807f000c722403780064c2a015c003214d00a636c838880430d2c43f887d11121f4c74a87d50fde04e49788f01014a0fd41fb86510ca63da40f2831b02a900660018731233a18c407940138e6200ca003c02f000e1bd4003803f000e216400385471d6e4fec394802101161c340098d6500320cec062401980320e8a009c01316a2180c5a940218026001c0158b4e8027007c009800700522b6403a8020805300dc0108045005900664689298802700a4009804f1755004e00387290052004c02080488027004c01480470116001c3948bab1762268c8be831d2696443400c8bae8027004c023808b17622eb408b8b028053011c04580070e52015c030802f0a8e00a437c804c80c3001c9fd802e80af001c02b805b8a8e00ba02bc08b008e) (q (ReplayFast.packedGroup 5 0x270c00280070012019c03280010022271a004c067006601d49638057137e2fbc4f840078002279a002c01d0003007c0088005000600046b38067005e01b45e392ef005500060038b0b0012014c02d92f1000200d45e1400780120014029800b02e6001c02d92f122161f7c3f4898c80170024029801907ee35dc3f487df006a2c1c5af8ba08013000c004802f0016006403886b500420e0403380150412005c2ce400b80de00ba004c003000a0064005801114a62aac557803900460c74004400b800a019c020801100450016019800b000a007c569400b803e00bc00580050006003c01e8a5915ce0c74038800d00c60964553400f8c060036038802100da018c576803f00362aa2005c02f020a01c2004c06700ae00b49778b1f16222f82002c0050022001e003806700ba18ec0328b04800b014c77e87d10faa0d2c00180191df63bf43e987e70fa21f5474a8ba9174a256c88580ad0da63c049788ee9245200140a9856f0a9a0bfc10f8124800b3bf43e987e70fa21f5474a910b015a3c04978815309960bfc1fa804307ed00063208a87000200443238b0a8003000400f86470c822a1c56940018bbe00041a5865300a63b8c05680090fba1f7c3e987e9263e0fd40db80308003001400086410c8e012c3268085001d001600086470c9a013c01d86410c5e00143e880250faa16d485e804d06964b9c02a80470016016403080448017177c014400581be4c7a000c5db0e1a0004002834b0fa20d143ea80271dc50016027931f046e4a1c28b400180020d2c32886470ca61b3c320800500d61794132800d2216009c1a28857263e3bf411e803723da002c28281e5023e004c2758126801747b42b584e3247a28bc2a6800a806f000432086cf0ca6191c3288005004e0d1498f823d00d61794132800d22160d2c42b811f09c63bf418a831b006e17542b581e50a0a1534096800b247a2e14523403783ba3da40a18050804f1b3c3298651000201ac2f28265001a442c3f4889707ee0fd4780831b03be0d2c0138efd0fa22074282854d0295009e0b981b702a900361a587dd0e921f7c3e98873113a1fa498f8efd02363c041fb83f5047a077c18d813f028220cc27384eb0ae100161a58ee30fbe1fa41fa8315170a2eea000c64d0c8e19040008005009601cc01b4005809e00ec5be802680030d2c32386530d9e00140348001001a02eca238f270fbe090c3f487a508520fd2002c6470696194432986cf000a177c77140058e921f7c44e87e90e260fdc00283f480b70d2c44a8897113a1f4c3ef87ef06ca501c885403580be01c4017403380ce00ca018c5a9006a08ec12080fd0062) (ReplayFast.packedGroup 1 0x1780010e5a00842f840018002000c00e806725dd000e00280030002019c004800700ca27da004c06700ca0122003c001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34006 : (runProg 6 (evenMask 217) (s34006,get4 s34006 0) p34006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h52 h64 h76 h84 h93 h95 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,(R Z4902 u76 76),Z775,Z775⟩,⟨(R u95 Z1635 95),Z5856,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2665,Z7208,Z2665,Z2665⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3860,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R (R Z5273 u42 42) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1866 u104 104),Z6350,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2874,Z7829,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),Z4248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5464 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6753,Z2196,Z2196⟩,(R u126 Z3201 126)⟩,⟨⟨Z559,Z4598,Z559,Z559⟩,⟨Z1341,(R Z5685 u36 36),Z1341,Z1341⟩,⟨(R u112 Z2433 112),(R Z6891 u28 28),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R Z4981 u42 42) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1677 1),Z5974,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2761,(R Z7297 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z269 u38 38),(R Z3976 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1023,(R (R Z5317 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1914,Z6506,Z1914,Z1914⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z415 65),Z4347,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z5496,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2232,Z6780,Z2232,Z2232⟩,(R u126 Z3291 126)⟩,⟨⟨(R u93 Z635 93),Z4686,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1422 84),(R (R Z5756 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6940,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z5031,Z884,Z884⟩,⟨(R u102 Z1739 102),(R Z6062 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2825,Z7506,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4042 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R Z5357 u36 36),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6642,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z487 u76 76),Z4460,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1226 84),(R (R Z5611 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u112 Z2273 112),Z6812,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3327⟩,⟨⟨Z680,(R (R Z4787 u36 36) u76 76),Z680,Z680⟩,⟨(R u93 Z1490 93),(R (R Z5779 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2550 121),Z7047,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5219,Z915,Z915⟩,⟨Z1794,Z6190,Z1794,Z1794⟩,⟨Z2854,(R Z7613 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),Z4196,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,Z5403,Z1118,Z1118⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6725,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,(R u121 Z3048 121)⟩,⟨⟨Z519,(R (R Z4558 u42 42) u106 106),Z519,Z519⟩,⟨Z1288,Z5644,Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6842 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3378⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4862 u42 42) u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1585 95),Z5810,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u52 Z2623 52),(R Z7108 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z788 112),Z4929,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u95 Z1641 95),Z5862,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u52 Z2677 52),Z7227,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R Z189 u76 76),Z3864,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1002 84),Z5286,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6374,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2878,Z7850,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4274 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5469 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6760,Z2212,Z2212⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z571 u28 28),Z4610,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1365 u28 28),(R Z5696 u36 36),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,(R Z6896 u104 104),Z2438,Z2438⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4996 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5990 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2770 u125 125),(R Z7413 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4002 u36 36) u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1049 u29 29),Z5322,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1960 102),Z6530,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z424 65),Z4358,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z5501,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2236,Z6793,Z2236,Z2236⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z647,Z4698,Z647,Z647⟩,⟨(R u84 Z1429 84),(R (R Z5760 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5048,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1751 102),Z6114,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2832,(R Z7524 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),Z4064,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5373 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6686 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z491 u106 106),(R Z4477 u36 36),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1235,(R (R Z5615 u42 42) u106 106),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u106 106),Z6818,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3339⟩,⟨⟨Z690,(R (R (R Z4828 u42 42) u76 76) u106 106),Z690,Z690⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5783 u42 42) u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u52 Z2576 52),Z7056,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5241,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,Z6218,Z1805,Z1805⟩,⟨Z2858,Z7642,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),(R Z4207 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1124,Z5409,Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z6731,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z540 u76 76),(R (R Z4568 u42 42) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5650,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z6863,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3385⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4866 u42 42) u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5826,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2651,(R Z7133 u28 28),Z2651,Z2651⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z800 112),(R (R Z4942 u42 42) u106 106),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1649,Z5868,Z1649,Z1649⟩,⟨Z2719,(R Z7253 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z5300,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1894 u38 38),(R Z6410 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u52 Z2897 52)⟩,⟨⟨(R Z386 u104 104),Z4306,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),Z5475,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,Z6765,Z2220,Z2220⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨Z621,Z4618,Z621,Z621⟩,⟨Z1375,(R Z5700 u36 36),Z1375,Z1375⟩,⟨Z2444,Z6903,Z2444,Z2444⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5017 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z6010 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7443,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z290,(R (R (R Z4012 u42 42) u76 76) u106 106),Z290,Z290⟩,⟨(R u93 Z1058 93),(R Z5340 u36 36),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6550 u28 28) u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,(R (R (R Z5588 u36 36) u42 42) u106 106),Z1217,Z1217⟩,⟨Z2240,Z6800,Z2240,Z2240⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u46 Z656 46),Z4722,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1438 84),(R (R Z5765 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2530,(R Z6994 u28 28),Z2530,Z2530⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z5056,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨Z2842,(R Z7589 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),Z4086,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R (R Z5378 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6714,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z497,(R Z4496 u36 36),Z497,Z497⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5627,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u46 Z2300 46),Z6826,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3353⟩,⟨⟨(R Z701 u110 110),(R (R (R (R Z4839 u36 36) u42 42) u76 76) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1542 126),(R (R Z5787 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2607 u116 116),Z7070,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5250 u36 36),Z943,Z943⟩,⟨Z1815,Z6298,Z1815,Z1815⟩,⟨Z2863,(R Z7696 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),Z4220,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,Z5417,Z1128,Z1128⟩,⟨(R u121 Z2123 121),(R Z6738 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071⟩,⟨⟨Z545,(R (R Z4575 u42 42) u106 106),Z545,Z545⟩,⟨Z1325,(R (R (R Z5667 u36 36) u42 42) u106 106),Z1325,Z1325⟩,⟨(R Z2423 u48 48),Z6871,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3397⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4890 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1604 95),Z5832,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2657,Z7175,Z2657,Z2657⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3694,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4954 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),Z7275,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5310,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1900 102),Z6446,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u1 Z395 1),Z4320,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1191,Z5485,Z1191,Z1191⟩,⟨Z2224,(R Z6769 u28 28),Z2224,Z2224⟩,(R u95 Z3255 95)⟩,⟨⟨(R u93 Z628 93),Z4674,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 Z1385 95),(R Z5705 u36 36),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 Z2490 112),(R Z6922 u28 28),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z5021,Z869,Z869⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6046,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u126 Z2813 126),(R Z7452 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z294,(R Z4030 u76 76),Z294,Z294⟩,⟨Z1072,Z5350,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z6602,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z452,(R (R Z4432 u42 42) u106 106),Z452,Z452⟩,⟨Z1222,(R Z5596 u36 36),Z1222,Z1222⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6807,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,Z3321⟩,⟨⟨(R u46 Z667 46),(R (R Z4739 u36 36) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u93 Z1481 93),(R (R Z5775 u42 42) u106 106),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u121 Z2542 121),Z7040,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1790 u36 36),Z6170,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2850,(R Z7593 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,Z5391,Z1110,Z1110⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6718,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u57 Z3034 57)⟩,⟨⟨Z514,(R Z4510 u36 36),Z514,Z514⟩,⟨(R u121 Z1276 121),Z5639,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6834 u104 104),Z2334,Z2334⟩,Z3372⟩,⟨⟨Z705,(R (R Z4847 u36 36) u76 76),Z705,Z705⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5794,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R Z2612 u116 116),Z7078,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3570⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3841,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z5268 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,Z6322,Z1848,Z1848⟩,⟨Z2868,(R (R Z7762 u28 28) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z340 7),Z4236,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5444 u36 36) u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u106 106),Z6749,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3120⟩,⟨⟨Z551,(R (R Z4582 u42 42) u106 106),Z551,Z551⟩,⟨Z1337,(R (R (R Z5671 u36 36) u42 42) u106 106),Z1337,Z1337⟩,⟨(R u112 Z2429 112),Z6887,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3417⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4895 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5836,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2661 u116 116),Z7198,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u48 48),(R Z4903 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u95 Z1637 95),Z5858,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u52 Z2667 52),(R Z7217 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u84 Z179 84),Z3861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R (R Z5274 u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6354,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2875,Z7831,Z2875,Z2875⟩⟩,⟨⟨Z360,Z4251,Z360,Z360⟩,⟨(R u71 Z1161 71),(R (R Z5465 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z6754 u28 28),Z2198,Z2198⟩,(R u126 Z3203 126)⟩,⟨⟨Z561,Z4600,Z561,Z561⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5686 u36 36),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u112 Z2434 112),Z6893,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4983,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2766 u125 125),Z7300,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3984 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1044 u29 29),Z5318,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1923,Z6510,Z1923,Z1923⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z418 65),Z4348,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),Z5497,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,(R Z6783 u28 28),Z2233,Z2233⟩,(R u126 Z3292 126)⟩,⟨⟨Z638,Z4688,Z638,Z638⟩,⟨Z1424,(R (R Z5757 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R Z6949 u28 28),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5033,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R Z6082 u104 104),Z1741,Z1741⟩,⟨Z2826,(R Z7512 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),(R Z4044 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5358 u36 36),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4464,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u84 Z1227 84),(R (R Z5612 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u112 Z2274 112),(R Z6813 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨Z683,(R (R (R Z4789 u42 42) u76 76) u106 106),Z683,Z683⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5780 u42 42) u106 106),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2551 121),Z7049,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨Z1796,(R Z6194 u28 28),Z1796,Z1796⟩,⟨Z2855,Z7615,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,Z5405,Z1119,Z1119⟩,⟨Z2083,(R Z6726 u104 104),Z2083,Z2083⟩,(R u121 Z3055 121)⟩,⟨⟨Z532,(R (R Z4565 u42 42) u106 106),Z532,Z532⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5645,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6844 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3380⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5814,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2625,(R Z7118 u28 28),Z2625,Z2625⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u112 Z794 112),Z4931,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u95 Z1642 95),Z5864,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7238 u28 28),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u84 Z1004 84),Z5289,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z6382 u104 104),Z1871,Z1871⟩,(R u52 Z2884 52)⟩,⟨⟨(R u71 Z365 71),(R (R Z4275 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5470 u42 42) u106 106),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2216,Z6761,Z2216,Z2216⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R Z572 u28 28),Z4612,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5697 u36 36),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2439,Z6897,Z2439,Z2439⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5001 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5998,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),Z7416,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,(R (R Z4004 u36 36) u76 76),Z287,Z287⟩,⟨(R u93 Z1051 93),Z5324,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1969 102),(R Z6538 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z427 65),Z4359,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5502,Z1212,Z1212⟩,⟨Z2237,Z6794,Z2237,Z2237⟩,(R u126 Z3303 126)⟩,⟨⟨Z652,Z4702,Z652,Z652⟩,⟨(R u84 Z1431 84),(R (R Z5762 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z6964,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z5052,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨Z2834,(R Z7568 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4082 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5374 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6690,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4478 u36 36),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z5616 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R Z6819 u28 28),Z2295,Z2295⟩,Z3341⟩,⟨⟨Z692,(R Z4832 u76 76),Z692,Z692⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5784 u42 42) u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7058 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5244,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,Z6230,Z1808,Z1808⟩,⟨Z2859,(R Z7645 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4214 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1125,Z5410,Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z6732,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z541 u76 76),(R (R Z4570 u42 42) u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1316,(R (R (R Z5663 u36 36) u42 42) u106 106),Z1316,Z1316⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4867 u42 42) u76 76) u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5828,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2652,(R Z7134 u28 28),Z2652,Z2652⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z804 112),Z4944,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1650,Z5869,Z1650,Z1650⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),Z5301,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1895 u38 38),Z6422,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5480,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2221,Z6766,Z2221,Z2221⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R Z624 u29 29),Z4637,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u95 Z1378 95),(R Z5701 u36 36),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2453,Z6905,Z2453,Z2453⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5018 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6014,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),(R Z7446 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4014 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1060 93),(R (R Z5342 u42 42) u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6554 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨Z436,(R Z4424 u36 36),Z436,Z436⟩,⟨(R u84 Z1219 84),(R Z5590 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2241,Z6803,Z2241,Z2241⟩,Z3317⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨(R Z1443 u76 76),(R (R Z5766 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2535 121),Z7037,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5193,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,Z6142,Z1779,Z1779⟩,⟨Z2843,(R Z7590 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z320 71),Z4104,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,(R (R Z5379 u42 42) u106 106),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z6715,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z499,(R Z4504 u36 36),Z499,Z499⟩,⟨(R u121 Z1270 121),Z5629,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2304 46),Z6828,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3355⟩,⟨⟨(R Z702 u110 110),(R (R Z4843 u36 36) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1544 126),(R (R Z5788 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2608 u116 116),(R Z7072 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R Z5253 u36 36),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1816,Z6306,Z1816,Z1816⟩,⟨Z2864,Z7717,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),Z4230,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5431 u36 36),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z547,(R (R Z4578 u42 42) u106 106),Z547,Z547⟩,⟨Z1326,(R (R (R Z5668 u36 36) u42 42) u106 106),Z1326,Z1326⟩,⟨(R Z2426 u48 48),Z6884,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3412⟩,⟨⟨(R u71 Z746 71),(R Z4891 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5833,Z1606,Z1606⟩,⟨Z2658,Z7189,Z2658,Z2658⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z4956 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2748,Z7289,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5311,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1902 102),Z6450,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u1 Z396 1),(R (R Z4330 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1196,Z5486,Z1196,Z1196⟩,⟨Z2226,Z6772,Z2226,Z2226⟩,(R u95 Z3256 95)⟩,⟨⟨Z629,Z4681,Z629,Z629⟩,⟨(R u95 Z1386 95),(R Z5706 u36 36),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 Z2499 112),Z6925,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,Z5026,Z873,Z873⟩,⟨(R (R Z1735 u36 36) u38 38),Z6050,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7482 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4032 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1076,(R (R (R Z5353 u36 36) u42 42) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6610 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z462 u42 42),Z4434,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1223,(R Z5597 u36 36),Z1223,Z1223⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z6808 u28 28),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,Z3322⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4741 u42 42) u76 76) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5776 u42 42) u106 106),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u121 Z2544 121),Z7041,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5203,Z907,Z907⟩,⟨Z1791,Z6174,Z1791,Z1791⟩,⟨Z2851,(R Z7594 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),Z4116,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,Z5392,Z1112,Z1112⟩,⟨(R (R Z2053 u36 36) u38 38),Z6719,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u121 Z3045 121)⟩,⟨⟨Z515,(R (R Z4553 u42 42) u106 106),Z515,Z515⟩,⟨(R u121 Z1277 121),Z5640,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6836,Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u7 Z707 7),(R (R Z4848 u36 36) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5802,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z952 84),(R (R Z5269 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1853,(R Z6330 u104 104),Z1853,Z1853⟩,⟨Z2869,Z7822,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z341 7),Z4240,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5446 u36 36),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6750,Z2189,Z2189⟩,(R Z3121 u116 116)⟩,⟨⟨Z553,(R (R Z4583 u42 42) u106 106),Z553,Z553⟩,⟨Z1338,(R Z5672 u36 36),Z1338,Z1338⟩,⟨(R u112 Z2430 112),Z6888,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3420⟩,⟨⟨Z758,(R Z4898 u76 76),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5837,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z7202,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z782 u48 48),(R Z4925 u36 36),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u95 Z1638 95),Z5860,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u52 Z2668 52),Z7220,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u84 Z183 84),Z3862,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R (R Z5275 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1868 u116 116),Z6358,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2876,Z7839,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z361 71),Z4263,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5467 u42 42) u106 106),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2202,Z6757,Z2202,Z2202⟩,(R u126 Z3204 126)⟩,⟨⟨Z564,Z4602,Z564,Z564⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5693 u36 36),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u112 Z2435 112),Z6894,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2767 u125 125),(R Z7322 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3986 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1046,Z5319,Z1046,Z1046⟩,⟨(R u102 Z1956 102),(R Z6514 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),Z5498,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2234,Z6787,Z2234,Z2234⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R u93 Z641 93),Z4691,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1425 84),(R (R Z5758 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6953,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z5042,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1744 102),Z6102,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2827,Z7516,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z312 7),Z4056,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1097 u30 30),(R Z5361 u36 36),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6654 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R (R Z4474 u36 36) u42 42) u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1228,(R (R Z5613 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2276,Z6815,Z2276,Z2276⟩,Z3333⟩,⟨⟨Z686,(R (R (R Z4803 u42 42) u76 76) u106 106),Z686,Z686⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5781 u42 42) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2556,Z7053,Z2556,Z2556⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R Z5235 u36 36),Z932,Z932⟩,⟨Z1797,Z6206,Z1797,Z1797⟩,⟨Z2856,Z7622,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),Z4204,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,Z5406,Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z6728,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3056 121)⟩,⟨⟨Z535,(R (R Z4566 u42 42) u106 106),Z535,Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5647,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R Z6845 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3382⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4864 u42 42) u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5823,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2626,(R Z7130 u28 28),Z2626,Z2626⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z798,Z4934,Z798,Z798⟩,⟨Z1643,Z5866,Z1643,Z1643⟩,⟨(R u52 (R (R Z2689 u20 20) u36 36) 52),(R Z7250 u28 28),(R u52 (R (R Z2689 u20 20) u36 36) 52),(R u52 (R (R Z2689 u20 20) u36 36) 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z5290,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,Z6390,Z1885,Z1885⟩,(R u52 Z2885 52)⟩,⟨⟨(R u71 Z366 71),(R (R Z4276 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R (R Z5471 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,Z6763,Z2217,Z2217⟩,Z3211⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R u95 Z1372 95),(R Z5698 u36 36),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2440,Z6898,Z2440,Z2440⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5013 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2800 126),(R Z7418 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4010 u42 42) u76 76) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1053,Z5325,Z1053,Z1053⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6542 u28 28),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z428 65),Z4360,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),Z5506,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2238,Z6795,Z2238,Z2238⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨Z1433,(R (R Z5763 u42 42) u106 106),Z1433,Z1433⟩,⟨(R u57 Z2516 57),Z6968,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z5054,Z897,Z897⟩,⟨(R u102 Z1757 102),Z6126,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2836,(R Z7578 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4083 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5376 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6698,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z493,(R Z4490 u36 36),Z493,Z493⟩,⟨(R u57 Z1245 57),Z5623,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2296 46),Z6822,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3351⟩,⟨⟨Z695,(R Z4835 u76 76),Z695,Z695⟩,⟨(R u126 Z1539 126),(R (R Z5785 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2596,Z7061,Z2596,Z2596⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z5245,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,⟨Z2860,(R Z7690 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z334,(R (R Z4215 u42 42) u106 106),Z334,Z334⟩,⟨Z1126,Z5411,Z1126,Z1126⟩,⟨(R Z2105 u42 42),Z6733,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z543 u76 76),(R (R Z4571 u42 42) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1317,(R (R (R Z5664 u36 36) u42 42) u106 106),Z1317,Z1317⟩,⟨Z2413,Z6868,Z2413,Z2413⟩,Z3388⟩,⟨⟨(R u71 Z740 71),(R Z4881 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1597 95),Z5829,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2655,(R Z7136 u28 28),Z2655,Z2655⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z805 u76 76),Z4946,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1652,Z5871,Z1652,Z1652⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7256 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5304,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1898 102),Z6426,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2913⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5482,Z1182,Z1182⟩,⟨Z2222,Z6767,Z2222,Z2222⟩,(R u95 Z3246 95)⟩,⟨⟨(R Z625 u29 29),Z4640,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u95 Z1379 95),(R Z5702 u36 36),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 Z2486 112),Z6906,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z5019 u42 42) u106 106),Z859,Z859⟩,⟨Z1706,Z6026,Z1706,Z1706⟩,⟨(R u126 Z2809 126),(R Z7449 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4026 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1064 93),Z5346,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6558 u28 28),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨Z440,(R (R Z4430 u42 42) u106 106),Z440,Z440⟩,⟨(R u84 Z1220 84),(R Z5592 u36 36),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,Z6805,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z663,Z4727,Z663,Z663⟩,⟨(R u95 (R u93 Z1475 93) 95),(R (R Z5767 u42 42) u106 106),(R u95 (R u93 Z1475 93) 95),(R u95 (R u93 Z1475 93) 95)⟩,⟨(R u121 Z2538 121),Z7038,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z5196 u36 36),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1787 u36 36),(R Z6150 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2846,(R Z7591 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u71 Z321 71),Z4110,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5380 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6716,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z500,(R Z4506 u36 36),Z500,Z500⟩,⟨(R u121 Z1271 121),Z5630,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,Z3357⟩,⟨⟨(R Z703 u110 110),(R (R Z4844 u36 36) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1545 126),Z5790,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2610 u116 116),Z7075,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z5254 u36 36),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1817,(R Z6310 u28 28),Z1817,Z1817⟩,⟨Z2865,Z7729,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),Z4231,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R (R Z5433 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3118 u116 116)⟩,⟨⟨Z548,(R (R Z4579 u42 42) u106 106),Z548,Z548⟩,⟨Z1328,(R (R (R Z5669 u36 36) u42 42) u106 106),Z1328,Z1328⟩,⟨Z2427,Z6885,Z2427,Z2427⟩,Z3413⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4892 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5834,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2659,(R Z7192 u28 28),Z2659,Z2659⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4958,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,Z7294,Z2757,Z2757⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),Z5314,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1903 102),(R Z6494 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u1 Z398 1),Z4334,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z5494,Z1197,Z1197⟩,⟨Z2228,Z6773,Z2228,Z2228⟩,(R u95 Z3257 95)⟩,⟨⟨(R u93 Z631 93),Z4682,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1391,(R Z5707 u36 36),Z1391,Z1391⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z6934,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z881,Z5027,Z881,Z881⟩,⟨(R (R Z1736 u36 36) u42 42),Z6054,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u126 Z2816 126),(R Z7491 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4038 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5354 u36 36),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z6634 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z472,Z4447,Z472,Z472⟩,⟨Z1224,(R (R Z5608 u42 42) u106 106),Z1224,Z1224⟩,⟨(R (R Z2267 u36 36) u48 48),Z6810,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,Z3323⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4774 u42 42) u76 76) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5777 u42 42) u106 106),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5210 u36 36),Z908,Z908⟩,⟨Z1792,Z6178,Z1792,Z1792⟩,⟨Z2852,(R Z7596 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),Z4191,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z5394,Z1114,Z1114⟩,⟨(R (R Z2054 u38 38) u48 48),Z6720,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u121 Z3046 121)⟩,⟨⟨Z517,(R (R Z4554 u42 42) u106 106),Z517,Z517⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5641,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6838,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4859 u42 42) u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5804,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u52 Z2619 52),Z7100,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3858,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z958,(R (R Z5271 u42 42) u106 106),Z958,Z958⟩,⟨Z1859,Z6334,Z1859,Z1859⟩,⟨Z2872,(R Z7824 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z342 7),Z4243,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5448 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2190,Z6751,Z2190,Z2190⟩,(R Z3123 u116 116)⟩,⟨⟨Z555,(R (R Z4584 u42 42) u106 106),Z555,Z555⟩,⟨Z1339,(R Z5683 u36 36),Z1339,Z1339⟩,⟨(R u112 Z2431 112),Z6889,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3422⟩,⟨⟨Z764,(R Z4899 u76 76),Z764,Z764⟩,⟨(R u95 Z1633 95),Z5854,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R Z2663 u116 116),Z7203,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u48 48),(R (R Z4927 u42 42) u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u95 Z1640 95),Z5861,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u52 Z2671 52),(R Z7222 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u84 Z186 84),Z3863,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),(R (R Z5276 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6362 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2877,(R Z7845 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z362 71),Z4264,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R (R Z5468 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z569 u28 28),Z4604,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5695 u36 36),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u112 Z2437 112),Z6895,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4992 u36 36) u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5986,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2769 u125 125),Z7398,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3990 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1047 u29 29),Z5321,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u102 Z1957 102),Z6518,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z422 65),Z4352,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),Z5500,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2235,Z6789,Z2235,Z2235⟩,(R u126 Z3301 126)⟩,⟨⟨(R u93 Z644 93),Z4696,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1427,(R (R Z5759 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2507,Z6958,Z2507,Z2507⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5044,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1750 102),Z6110,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2830,Z7521,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),Z4060,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5362 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z6674 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R (R Z4476 u36 36) u42 42) u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1232,(R (R Z5614 u42 42) u106 106),Z1232,Z1232⟩,⟨(R u112 Z2285 112),Z6817,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3337⟩,⟨⟨Z689,(R Z4807 u76 76),Z689,Z689⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5782 u42 42) u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2560,Z7055,Z2560,Z2560⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R (R Z5237 u42 42) u106 106),Z935,Z935⟩,⟨Z1799,(R Z6214 u104 104),Z1799,Z1799⟩,⟨Z2857,(R Z7624 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),(R Z4205 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1123,Z5407,Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z6730,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3057 121)⟩,⟨⟨Z538,(R (R Z4567 u42 42) u106 106),Z538,Z538⟩,⟨(R (R Z1312 u28 28) u58 58),Z5649,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6847 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3384⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4865 u42 42) u76 76) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5825,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2632,(R (R Z7132 u28 28) u104 104),Z2632,Z2632⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 Z799 112),(R Z4940 u36 36),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1646,Z5867,Z1646,Z1646⟩,⟨(R u52 (R (R Z2691 u20 20) u36 36) 52),(R (R Z7252 u28 28) u104 104),(R u52 (R (R Z2691 u20 20) u36 36) 52),(R u52 (R (R Z2691 u20 20) u36 36) 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5291,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),Z6398,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2888⟩,⟨⟨(R u71 Z368 71),Z4278,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5472 u42 42) u106 106),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2219,Z6764,Z2219,Z2219⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z620 u29 29),Z4616,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 Z1373 95),(R Z5699 u36 36),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2441,Z6900,Z2441,Z2441⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5015 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z6006,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2803 126),(R Z7439 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4011 u42 42) u76 76) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1054 93),Z5326,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6546 u28 28),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),Z5507,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2239,Z6799,Z2239,Z2239⟩,(R u126 Z3305 126)⟩,⟨⟨Z654,Z4716,Z654,Z654⟩,⟨(R u84 Z1435 84),(R (R Z5764 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),Z6991,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5055,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u106 106),(R Z6130 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2839,Z7587,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4084 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R (R Z5377 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z496,(R Z4492 u36 36),Z496,Z496⟩,⟨(R u121 Z1265 121),Z5626,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2297 46),Z6823,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3352⟩,⟨⟨(R Z700 u110 110),(R Z4836 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5786 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2605,Z7069,Z2605,Z2605⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R (R Z5248 u36 36) u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,Z6294,Z1814,Z1814⟩,⟨Z2862,(R (R Z7692 u28 28) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),Z4218,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,Z5415,Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z6735,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3069⟩,⟨⟨(R Z544 u76 76),(R (R Z4574 u42 42) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1322,(R (R (R Z5666 u36 36) u42 42) u106 106),Z1322,Z1322⟩,⟨Z2415,(R Z6869 u104 104),Z2415,Z2415⟩,Z3390⟩,⟨⟨(R u71 Z742 71),(R Z4889 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1598 95),Z5831,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2656,Z7173,Z2656,Z2656⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z4949,Z811,Z811⟩,⟨Z1658,Z5872,Z1658,Z1658⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7273 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5306,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1899 102),(R Z6430 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u1 Z392 1),Z4319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z5483,Z1184,Z1184⟩,⟨Z2223,Z6768,Z2223,Z2223⟩,Z3254⟩,⟨⟨Z626,Z4644,Z626,Z626⟩,⟨(R u95 Z1384 95),(R Z5704 u36 36),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 Z2487 112),Z6920,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z5020 u42 42) u106 106),Z864,Z864⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7450 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4028 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1067 93),Z5347,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1977,(R Z6566 u28 28),Z1977,Z1977⟩,(R u121 Z2961 121)⟩,⟨⟨Z446,(R (R Z4431 u42 42) u106 106),Z446,Z446⟩,⟨(R u84 Z1221 84),(R Z5594 u36 36),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,Z6806,Z2252,Z2252⟩,Z3319⟩,⟨⟨(R u46 Z665 46),Z4732,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u95 (R u93 Z1476 93) 95),(R (R Z5774 u42 42) u106 106),(R u95 (R u93 Z1476 93) 95),(R u95 (R u93 Z1476 93) 95)⟩,⟨(R u121 Z2541 121),Z7039,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R (R Z5198 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1788 u36 36),Z6166,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,(R (R Z7592 u28 28) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),Z4111,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,(R (R Z5381 u42 42) u106 106),Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z6717,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z503,(R Z4508 u36 36),Z503,Z503⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5631,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2332,Z6833,Z2332,Z2332⟩,Z3359⟩,⟨⟨(R Z704 u110 110),(R (R Z4846 u36 36) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),Z5793,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,Z7076,Z2611,Z2611⟩,Z3568⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨(R u84 Z947 84),(R Z5257 u36 36),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1846,Z6318,Z1846,Z1846⟩,⟨Z2866,(R Z7753 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z339 7),Z4232,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5441,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3119 u116 116)⟩,⟨⟨Z550,(R (R Z4580 u42 42) u106 106),Z550,Z550⟩,⟨Z1336,(R (R (R Z5670 u36 36) u42 42) u106 106),Z1336,Z1336⟩,⟨(R u112 Z2428 112),Z6886,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3415⟩,⟨⟨(R u71 Z749 71),(R Z4893 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5835,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2660 u116 116),Z7195,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4963,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z5970,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,Z7295,Z2758,Z2758⟩⟩,⟨⟨Z268,(R (R Z3935 u42 42) u106 106),Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5315 u36 36),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1905 102),Z6502,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u1 Z402 1),Z4340,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1202,Z5495,Z1202,Z1202⟩,⟨Z2230,Z6776,Z2230,Z2230⟩,(R Z3258 u125 125)⟩,⟨⟨Z632,Z4683,Z632,Z632⟩,⟨Z1421,(R (R Z5755 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6939,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5030,Z882,Z882⟩,⟨(R (R (R Z1738 u36 36) u38 38) u42 42),Z6058,(R (R (R Z1738 u36 36) u38 38) u42 42),(R (R (R Z1738 u36 36) u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7502 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4040 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z5355 u36 36),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z483,Z4452,Z483,Z483⟩,⟨(R u84 Z1225 84),(R (R Z5609 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z6811,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,Z3326⟩,⟨⟨Z679,(R Z4778 u76 76),Z679,Z679⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5778 u42 42) u106 106),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u121 Z2548 121),Z7046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5212 u42 42) u106 106),Z909,Z909⟩,⟨Z1793,Z6182,Z1793,Z1793⟩,⟨Z2853,Z7612,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z327 71),Z4195,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,Z5395,Z1116,Z1116⟩,⟨(R (R Z2055 u36 36) u48 48),Z6724,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u121 Z3047 121)⟩,⟨⟨Z518,(R (R Z4556 u42 42) u106 106),Z518,Z518⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5642,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6841 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3376⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5808,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u52 Z2620 52),Z7104,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3859,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z969,(R (R Z5272 u42 42) u106 106),Z969,Z969⟩,⟨(R (R Z1865 u104 104) u116 116),Z6346,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2873,(R Z7826 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z343 7),Z4246,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5449 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6752,Z2194,Z2194⟩,(R u126 Z3200 126)⟩,⟨⟨Z557,(R (R Z4586 u42 42) u106 106),Z557,Z557⟩,⟨Z1340,(R Z5684 u36 36),Z1340,Z1340⟩,⟨(R u112 Z2432 112),Z6890,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3424⟩,⟨⟨Z770,(R Z4901 u76 76),Z770,Z770⟩,⟨(R u95 Z1634 95),Z5855,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R Z2664 u116 116),Z7204,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34006 ok34006)
