import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214255627) (lf 90117) (lf 90117)) (node (lf 11068532859376786292748) (lf 1144016568389681204) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 1035951066443415638) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 7305703376888051138596) (lf 8523817079) (lf 8523817079))) (node (node (lf 139275) (lf 15033524320) (lf 139275) (lf 139275)) (node (lf 101717107957911) (lf 7527172402059630149686) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 12349243515) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8191246189211708604484) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 864793387331960872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 8634031091878768312378) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 12349259924) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293521)) (node (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 123158724870216) (lf 5436416071) (lf 5436416071)) (node (lf 61030076604459) (lf 999889287296827428) (lf 61030076604459) (lf 61030076604459)) (lf 918820090991050763))) (node (node (node (lf 1597575) (lf 109960491614280) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 1117004865827602484) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 17046683734) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144050661371723958) (lf 8560081975002093977638) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1433735) (lf 85767678656540) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843419) (lf 792714907673296908) (lf 1843419) (lf 1843419)) (node (lf 3309863) (lf 8781695128555888640080) (lf 3309863) (lf 3309863))) (node (node (lf 19059154956) (lf 1117004865827602472) (lf 19059154956) (lf 19059154956)) (node (lf 14161584323) (lf 139650460008506) (lf 14161584323) (lf 14161584323)) (node (lf 1044961022799544484) (lf 111061413036106) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424613)) (node (node (lf 125355869642884) (lf 9371864818334892130348) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 13690912844) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 909834886935298116) (lf 7315742765) (lf 7315742765)) (lf 3489988619))) (node (node (node (lf 13221666949) (lf 981901273039798283) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 139646433148980) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 139652607492186) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 8560289140584953397286) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879587985) (lf 136349911810076) (lf 11879587985) (lf 11879587985)) (node (lf 855786745484361882) (lf 8486511180285328752694) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701855) (lf 6272586616372495335436) (lf 69825498701855) (lf 69825498701855)) (lf 3326257)) (node (node (lf 10805829787) (lf 14630469672) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 12885606464) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 101166882127920) (lf 135805324288199) (lf 135805324288199)) (lf 3285391)) (node (node (lf 3288670247) (lf 119858310889516) (lf 3288670247) (lf 3288670247)) (node (lf 129207314768067) (lf 9371999943915899535436) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452463) (lf 7674611231267590848538) (lf 140203773452463) (lf 140203773452463)) (lf 94561490010123))) (node (node (node (lf 1663115) (lf 704523) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 15704342580) (lf 12550856883) (lf 12550856883)) (node (lf 794711) (lf 136354743648356) (lf 794711) (lf 794711)) (node (lf 3318163) (lf 8781695110963702595632) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 5771788328) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117039) (lf 139650191573046) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321377) (lf 999900281742016524) (lf 15101321377) (lf 15101321377)) (lf 3375425)) (node (node (lf 864779649745649808) (lf 17046683688) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 1071967771921596490) (lf 57731273269289) (lf 57731273269289)) (lf 3441021)) (node (node (lf 129204227498147) (lf 139649520484396) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 123159530176596) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 101166882226224) (lf 811091) (lf 811091)) (lf 125351036878859)))) (node (node (node (node (lf 548875) (lf 954865384912748602) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 12885426228) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1035953265466703958) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 891813892295540772) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 15301640203) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844702937114) (lf 12349341819) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326235) (lf 8781650085962545086532) (lf 3326235) (lf 3326235))) (node (node (lf 102815008776339) (lf 1116994970222805032) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389089) (lf 12482953274) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930162274341) (lf 130851951247470) (lf 59930162274341) (lf 59930162274341)) (lf 3539285)) (node (node (lf 29140078370853) (lf 8412580083304722071596) (lf 29140078370853) (lf 29140078370853)) (node (lf 598087) (lf 126457259802696) (lf 598087) (lf 598087)) (node (lf 109412288167125515646877738) (lf 792727002972291114) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85767678558219))) (node (node (node (lf 1335443) (lf 954875276826345483) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 1026937269984591924) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 123159932829786) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712122600) (lf 7453340380972290916390) (lf 16712122600) (lf 16712122600))) (node (node (lf 1695919) (lf 85767678754844) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 1008906378532274230) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843413) (lf 891794099475628044) (lf 1843413) (lf 1843413)) (lf 3162411)) (node (node (lf 86322065875085) (lf 14227767336) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 109964048269376) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 792723704303190052) (lf 61029942616135) (lf 61029942616135)) (lf 3359079)) (node (node (lf 10847144907794660253730) (lf 8486457131592242069548) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1044949476249747652) (lf 119860458373196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1071978767172091998) (lf 1957999) (lf 1957999)) (lf 116557292929064))) (node (node (node (lf 1630343) (lf 1053958868151468043) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 14630469684) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 126458870415456) (lf 14295916693) (lf 14295916693)) (node (lf 14093884496544365527102) (lf 909828291207708714) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1204243) (lf 954857684640038952) (lf 1204243) (lf 1204243)) (node (lf 69823350956087) (lf 9371954895824997842998) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 8191048000041778364428) (lf 140202833862875) (lf 140202833862875)) (lf 3473717)) (node (node (lf 10671579287) (lf 1053965465221333032) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 9371927879724791709760) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 108864000393286) (lf 135805726941383) (lf 135805726941383)) (lf 3359091)) (node (node (lf 7046766629) (lf 8634085127377715462188) (lf 7046766629) (lf 7046766629)) (node (lf 8634058123378647646346) (lf 1008922871206690900) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144045712696787118) (lf 7453340374375221149722) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1008900883859898412))) (node (node (node (lf 81000834017446539126980612) (lf 1008926172627337306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 17046683700) (lf 12550824083) (lf 12550824083)) (node (lf 6510256201) (lf 139653412798566) (lf 6510256201) (lf 6510256201)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913))) (node (node (lf 116558232961156) (lf 426024) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866551) (lf 8486367067296275890234) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 918828887084269612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736550504854519879) (lf 9371900862525073948744) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 13282128667113555558440) (lf 1071984264596013160) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359103)) (node (node (lf 129205167022243) (lf 100061329932340) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758931085) (lf 9150621005030519259220) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 127555698163816) (lf 2023651) (lf 2023651)) (lf 837769595577647158)))) (node (node (node (node (lf 1106053) (lf 1026922976333217803) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 1008916274136809524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1053968763756265558) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1071957877390688292) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 15704342539) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 127555697860712) (lf 14698569931) (lf 14698569931)) (node (lf 3473693) (lf 8191291226307494019142) (lf 3473693) (lf 3473693))) (node (node (lf 8043492070650799079562) (lf 12885426216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272032) (lf 9371927876426256826426) (lf 106115624272032) (lf 106115624272032)) (node (lf 107598678076771388835266596) (lf 1044919785878257690) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 88255274378863047984037892) (lf 7822338316140471222316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 598085) (lf 8486457149184428113996) (lf 598085) (lf 598085)) (node (lf 129207851638955) (lf 909823891819020336) (lf 129207851638955) (lf 129207851638955)) (lf 1008892084880637963))) (node (node (node (lf 106501) (lf 981896878281670732) (lf 106501) (lf 106501)) (node (lf 16040468655) (lf 1144030862041055284) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 9371972930014716657754) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712007864) (lf 7674737338654227218470) (lf 16712007864) (lf 16712007864))) (node (node (lf 3288473613) (lf 9150449837458353291292) (lf 3288473613) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 12214517814) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1745053) (lf 1044916486806503436) (lf 1745053) (lf 1745053)) (lf 3309867)) (node (node (lf 10805813397) (lf 123151745466408) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 8486421113790339317824) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 101166211039270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342697)) (node (node (lf 127005875298467) (lf 1008900880974135340) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 909815095994433562) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 125351036780555))) (node (node (node (lf 1138699) (lf 119856096297046) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 15033172020) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151175) (lf 9150639026026098540640) (lf 5839151175) (lf 5839151175)) (node (lf 140204243271902) (lf 855785096081817648) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161191059) (lf 11543085096) (lf 14161191059) (lf 14161191059)) (node (lf 96114251522628260181950494) (lf 9371972910223507357750) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479630) (lf 8191102043237306908684) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3359035)) (node (node (lf 14966579351) (lf 15301640232) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 9371981922920320254016) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 130854232948846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633)) (node (node (lf 58827831877675) (lf 125355869110316) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 14227783764) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 792723705108496420) (lf 958547) (lf 958547)) (lf 11543863340))) (node (node (node (lf 95118293049477) (lf 14630469643) (lf 95118293049477) (lf 95118293049477)) (node (lf 169332575739940) (lf 8486340043499488362550) (lf 169332575739940) (lf 169332575739940)) (node (lf 696393) (lf 9372063010803357253738) (lf 696393) (lf 696393)) (node (lf 3326221) (lf 936859785516154954) (lf 3326221) (lf 3326221))) (node (node (lf 86871553228934) (lf 864791188308672552) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551833759) (lf 9371846811632964010042) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 8781650055176219508748) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 2886000675) (lf 11543150636) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1053952271081717832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 91270203752486) (lf 136904835915977) (lf 136904835915977)) (lf 3506559)) (node (node (lf 8633913991695749628042) (lf 1116992771199516724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 136353669906516) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 999910178688843850) (lf 1859763) (lf 1859763)) (lf 954863185889493046)))) (node (node (node (node (lf 1597573) (lf 1008911876090232843) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1008918473160097844) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 15704342614) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 828759099599880230) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 16643981323) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 87970863480844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 8781650087062056714310) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 13422362664) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 9371981919621785370682) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 96767761874992) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 125355869642914) (lf 8412634126500250615852) (lf 125355869642914) (lf 125355869642914)) (node (lf 7047094345) (lf 1008918473160179788) (lf 7047094345) (lf 7047094345)) (node (lf 129207784521898) (lf 122058139943006) (lf 129207784521898) (lf 129207784521898)) (lf 1053928084040663068))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 126450683002932) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 128657491050586) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 8560199068592405823526) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 1026906483659030556) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454634) (lf 8486484158687564480566) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034775) (lf 792716007184924684) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 1302559) (lf 704552) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 8043735284817523802176) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 999890386674237478) (lf 128108608643239) (lf 128108608643239)) (lf 3457387)) (node (node (lf 1035927981531652230) (lf 11543429164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 9371972922318135263308) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994799) (lf 828755800259641370) (lf 131407411994799) (lf 131407411994799)) (lf 1105960))) (node (node (node (lf 614411) (lf 126452897726550) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 1117018059967332404) (lf 3691421747) (lf 3691421747)) (node (lf 8120885333) (lf 126459138850916) (lf 8120885333) (lf 8120885333)) (node (lf 1148553160883421374) (lf 1044936280431722544) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013756563) (lf 105557411659816) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117051) (lf 128655075131446) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 8191120057635816423436) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522875)) (node (node (lf 123708011454623) (lf 15704342568) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 139650862661696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 936856484565352516) (lf 66527500755045) (lf 66527500755045)) (lf 3219847)) (node (node (lf 90068884532267569981440010) (lf 128654404042796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 8486484175180238897236) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 101166211137574) (lf 974899) (lf 974899)) (lf 116557561364532))) (node (node (node (lf 7526974222789667537028) (lf 1026943869671735392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 7527136373262611120182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 991329) (lf 747674512212148236) (lf 991329) (lf 991329)) (node (lf 3260687) (lf 7674755366246876266558) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1053942375476805672) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751483038) (lf 112162668904506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007363) (lf 90170021019684) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 15235063971) (lf 7527091331768779194412) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 747687708163620900) (lf 136355080093896) (lf 136355080093896)) (lf 819740897712504843)) (node (node (lf 24741897609229) (lf 102260353220660) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1035947767908483158) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7305658340891777351716) (lf 958565) (lf 958565)) (lf 981884780365135883))))) (node (node (node (node (node (lf 286725) (lf 12214951990) (lf 286725) (lf 286725)) (node (lf 11068532857727317475340) (lf 918839882200645684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 15033172054) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 7453277329477995986980) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 1144037459110920203) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 900819986804178998) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 127553281941608) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 8560181070686570725444) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 102260353220648) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369022) (lf 116560715481146) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 104463672180798) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 9150593976835685220424) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 792724803949035558) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 918820095219302428))) (node (node (node (lf 1204363) (lf 1008916276754251848) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 116554004594740) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 1144050653250650198) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1026906483658653724) (lf 1695879) (lf 1695879)) (node (lf 16644513974) (lf 116560447045686) (lf 16644513974) (lf 16644513974)) (node (lf 1794261) (lf 101165003014156) (lf 1794261) (lf 1794261)) (node (lf 3326247) (lf 8781695136252470034526) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 116554004594728) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 9372062984415078187066) (lf 15235326147) (lf 15235326147)) (node (lf 125909249589412) (lf 114359947919440) (lf 125909249589412) (lf 125909249589412)) (lf 3457381)) (node (node (lf 56627600613411) (lf 954857684774584364) (lf 56627600613411) (lf 56627600613411)) (node (lf 128107132035269) (lf 1117004865827684428) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 909835986446925894) (lf 7315693645) (lf 7315693645)) (lf 9328558120))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 13221798021) (lf 13221798021)) (node (lf 91880723694654925561987088) (lf 1008926169741606964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933445) (lf 8486529217773582450784) (lf 5704933445) (lf 5704933445)) (node (lf 14093884496544902529118) (lf 8781650069469870669862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027071633) (lf 819749693805658152) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 8634085132875273601078) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 828747003226963980) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 10805829783) (lf 1117012562409111592) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 1144019866924793920) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 909823891684802608) (lf 128108608413863) (lf 128108608413863)) (lf 3309935)) (node (node (lf 57727649128487) (lf 9371927868729675431980) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 136353133035596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712696983758) (lf 7453277323980437848090) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 819749693805658123))) (node (node (node (lf 1155085) (lf 1138774) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1117021358502264884) (lf 12282388643) (lf 12282388643)) (node (lf 8120885321) (lf 139653278580836) (lf 8120885321) (lf 8120885321)) (node (lf 3449251) (lf 909831590682116158) (lf 3449251) (lf 3449251))) (node (node (lf 85771907383428) (lf 119852807651368) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117023) (lf 9372062982216054931510) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101206689) (lf 1044936278015803404) (lf 15101206689) (lf 15101206689)) (lf 3408193)) (node (node (lf 1008894837821505680) (lf 1144050653250650152) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687899719) (lf 954873077937373256) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1071971070456479824) (lf 66527500738633) (lf 66527500738633)) (lf 3473789)) (node (node (lf 129205167038635) (lf 837769590141796404) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432133) (lf 9150593983432754987092) (lf 14027432133) (lf 14027432133)) (node (lf 811059) (lf 909823892490108976) (lf 811059) (lf 811059)) (lf 125353654517812)))) (node (node (node (node (lf 286739) (lf 102260353220619) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 918844280247222324) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1053967664244621398) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 909828290805055524) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 15301959780) (lf 647215) (lf 647215)) (node (lf 135802102669479) (lf 9371846809433940754486) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388194831515674) (lf 792723702625468452) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 8781695121958818873412) (lf 3375389) (lf 3375389))) (node (node (lf 120409073901723) (lf 1144016568389681192) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 1144016568389910586) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280644) (lf 747682210471264282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067)) (node (node (lf 55528357437477) (lf 8633941012189639344172) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 128656283091016) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962059) (lf 101166479491114) (lf 131407411962059) (lf 131407411962059)) (lf 85771235803164))) (node (node (node (lf 1597587) (lf 954875280517398604) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 1053958868151468084) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 9150593986731289870426) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905708339384) (lf 8560145025396877279270) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7600842271574581133446) (lf 10469408796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104751532957909034) (lf 1026920777310191670) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843405) (lf 909808497985142796) (lf 1843405) (lf 1843405)) (lf 3195179)) (node (node (lf 10537361557) (lf 1117009263874179112) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 9371846814931498893376) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 101166076821540) (lf 61029942616103) (lf 61029942616103)) (lf 3408231)) (node (node (lf 10847144912193109426215) (lf 116559775957036) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 127556839325892) (lf 8634085144969901506636) (lf 127556839325892) (lf 127556839325892)) (node (lf 69826438324327) (lf 738678310154043418) (lf 69826438324327) (lf 69826438324327)) (lf 116553870016523))) (node (node (node (lf 335889) (lf 1053958870366240852) (lf 335889) (lf 335889)) (node (lf 106114751766673) (lf 1117012562409111604) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 9150621011627589025888) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310388959) (lf 1044936280029069354) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 94563771711528) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 8486529194683838267446) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195679) (lf 8781343810401557757964) (lf 123710025195679) (lf 123710025195679)) (lf 3506485)) (node (node (lf 12819095707) (lf 15033172008) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 123158187999296) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 111063023648842) (lf 135805726941351) (lf 135805726941351)) (lf 3424627)) (node (node (lf 7046832169) (lf 123156845821996) (lf 7046832169) (lf 7046832169)) (node (lf 8634058124478159274122) (lf 1026937269984608340) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144045712428351662) (lf 7453376403172240179226) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1035922481624170540))) (node (node (node (lf 95117487743109) (lf 1026940568519524363) (lf 95117487743109) (lf 95117487743109)) (node (lf 837769598262853778) (lf 1144050653250650164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967253) (lf 9372063008604333998182) (lf 8120967253) (lf 8120967253)) (node (lf 3293449) (lf 936857586492899398) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 136347495333928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866543) (lf 105565599039546) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 8191246158425383026700) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 1008911880453062800) (lf 94563771777068) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113812943986883) (lf 981894675970048072) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282196222757367775272) (lf 101165405749274) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3383707)) (node (node (lf 6862972516324592599178) (lf 1008906378532012084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 128657088397396) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 909831589071503422) (lf 2023635) (lf 2023635)) (lf 918834384642424843)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 96768634470540) (lf 13422362676) (lf 96768634470540) (lf 96768634470540)) (node (lf 8781650092566125297862) (lf 15435874390) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 7453340379872779288612) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 15704612970) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569883) (lf 1071978764957499486) (lf 14698569883) (lf 14698569883)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539944263818) (lf 1144019866924613672) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115624206496) (lf 123157785346106) (lf 106115624206496) (lf 106115624206496)) (node (lf 107598678076773038304034852) (lf 1071941383642529818) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139)) (node (node (lf 125905692565667) (lf 918828887755554860) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 8634031101774372962380) (lf 7047028805) (lf 7047028805)) (node (lf 130857656139978) (lf 104465953898558) (lf 130857656139978) (lf 130857656139978)) (lf 1008892087766876188))) (node (node (node (lf 303109) (lf 1008918476045942860) (lf 303109) (lf 303109)) (node (lf 11745452199) (lf 119852807929908) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 126458467762266) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 8191246172719034187814) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 954848888681562140) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 1116992771199778870) (lf 105015911276715) (lf 105015911276715)) (node (lf 1679517) (lf 1071938084570775564) (lf 1679517) (lf 1679517)) (lf 3440941)) (node (node (lf 10805813389) (lf 125351037157416) (lf 10805813389) (lf 10805813389)) (node (lf 55531042021443) (lf 8633995066380284166208) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 882796796362391590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083)) (node (node (lf 819750800901554310) (lf 1026915279752052780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 8634103159368411021388) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361574202983892762670) (lf 936836693758705690) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 125353654517800))) (node (node (node (lf 106507) (lf 123154362794070) (lf 106507) (lf 106507)) (node (lf 105564995960976) (lf 1117015860944044084) (lf 105564995960976) (lf 105564995960976)) (node (lf 6376054855) (lf 136354475212896) (lf 6376054855) (lf 6376054855)) (node (lf 140204243271870) (lf 891813893100847152) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403111059) (lf 1116987273641295912) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405495) (lf 126456051843126) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 828755799320117260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391803)) (node (node (lf 14966841503) (lf 1117018059967332392) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 128655746220096) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 909831588266197054) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251)) (node (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1117009263874195540) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 909817295420342308) (lf 1007735) (lf 1007735)) (lf 1144008872681259052))) (node (node (node (lf 112711552835717) (lf 14630871130) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 991317) (lf 139654620758136) (lf 991317) (lf 991317)) (node (lf 3162383) (lf 999913478834339920) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 900819985864507432) (lf 100065692762246) (lf 100065692762246)) (node (lf 7084410014100092207262) (lf 918836584336949306) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 8781695091172493295628) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 11208532131) (lf 1116987273641361452) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 13422477384) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 96767761891376) (lf 136904835899593) (lf 136904835899593)) (lf 3539327)) (node (node (lf 1417261) (lf 1144014369366392884) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 139652204838996) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 999913477223727184) (lf 1728691) (lf 1728691)) (lf 100064618528822)))) (node (node (node (node (lf 1138823) (lf 12885426187) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 1026932871938015284) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1117021358502264918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 7010555472807673069606) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433739) (lf 16644137080) (lf 1433739) (lf 1433739)) (node (lf 136902151184567) (lf 9150503894947532996662) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 738671712144752652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 8781650089261079969866) (lf 3162407) (lf 3162407))) (node (node (lf 19059154970) (lf 112155958018088) (lf 19059154970) (lf 19059154970)) (node (lf 5033746499) (lf 128655343566906) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 12349341844) (lf 128108474179749) (lf 128108474179749)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 8633995055385167888428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 860233) (lf 1026932871938097228) (lf 860233) (lf 860233)) (node (lf 1071985919098699946) (lf 127555698081896) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 128649974693940) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9150639022727563657306) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 8781559997477323096102) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 10469687324) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454618) (lf 119858981978166) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701915) (lf 855766401968226316) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 4228112411) (lf 136347495612456) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 116561118134336) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1044926382948024358) (lf 135805726957799) (lf 135805726957799)) (lf 3162479)) (node (node (lf 8486322024707295297670) (lf 1116987273641639980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 126457528238156) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485263) (lf 7231889373497756303386) (lf 140203773485263) (lf 140203773485263)) (lf 327691))) (node (node (node (lf 1155211) (lf 126453166162006) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 1144039658134208564) (lf 3959857203) (lf 3959857203)) (node (lf 712789) (lf 9371981942711529554020) (lf 712789) (lf 712789)) (node (lf 3187075) (lf 1071957878195994672) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 109955995041832) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372719) (lf 9150639002936354357302) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 8781415867995595816972) (lf 1843297) (lf 1843297)) (lf 3211583)) (node (node (lf 106113677893777) (lf 1117021358502264872) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 918844280918343752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498665) (lf 1071964473386713156) (lf 57731273498665) (lf 57731273498665)) (lf 3375485)) (node (node (lf 102816082665643) (lf 9150638997438796218412) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432139) (lf 8634058127770183745620) (lf 14027432139) (lf 14027432139)) (node (lf 1007715) (lf 909818394931970086) (lf 1007715) (lf 1007715)) (lf 5771788299))) (node (node (node (lf 7527046280383705464964) (lf 1053965467436007520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1396180759832092722) (lf 864791189785149494) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 991305) (lf 792710508485935116) (lf 991305) (lf 991305)) (node (lf 3293455) (lf 8191264200311683235902) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 12214255656) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588483047582) (lf 9150503897146556252218) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 91269532647462) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 11476983971) (lf 819749695953223724) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 119860189937736) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080077512) (lf 765702106673135652) (lf 136355080077512) (lf 136355080077512)) (lf 819740903416971292)) (node (node (lf 26941055082509) (lf 981886979388424244) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1053962166686400598) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 7453232293481722200100) (lf 958549) (lf 958549)) (lf 981884783653765174))))) (node (node (node (node (node (lf 548869) (lf 918836583665713163) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 1026926274868150324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 1117015860944044118) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 8560081973902582349860) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 1144037459983581280) (lf 647185) (lf 647185)) (node (lf 105015777091735) (lf 8265042165009354391606) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002698) (lf 765696606900404250) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 8191291225207982391364) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 1026922976333217832) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475369008) (lf 1026922976333447226) (lf 21475369008) (lf 21475369008)) (node (lf 55531981545509) (lf 111060741947466) (lf 55531981545509) (lf 55531981545509)) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 9371954905720602493000) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133265261609002) (lf 101166211055654) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 954848888546885643))) (node (node (node (lf 1335435) (lf 13422878792) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 981901273039798324) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 8486511200076538052698) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 1044936279760633894) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 1116978477548240924) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 9150539923744552026166) (lf 16644571321) (lf 16644571321)) (node (lf 1794253) (lf 855765302456598540) (lf 1794253) (lf 1794253)) (lf 3424553)) (node (node (lf 88521223397517) (lf 1008922871206674472) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 7822320312737077985344) (lf 13624729795) (lf 13624729795)) (node (lf 127558718357668) (lf 130852622336110) (lf 127558718357668) (lf 127558718357668)) (lf 3506533)) (node (node (lf 56628540153895) (lf 8043735273822407524396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747652) (lf 1144026463994560588) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693613) (lf 936859783234453578) (lf 7315693613) (lf 7315693613)) (lf 102263909990440))) (node (node (node (lf 1237127) (lf 1026937269984591883) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 1026940568519524404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531287650685304900) (lf 125359358771296) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14093884496544902529086) (lf 7453277332776530870314) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 864785690750451752) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244535) (lf 123157516910646) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 7010456379322219577356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391797)) (node (node (lf 12819112095) (lf 1144034160575987752) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 8486484164185122619456) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 1044931880506163248) (lf 131407143526599) (lf 131407143526599)) (lf 3342703)) (node (node (lf 7046766631) (lf 8412724198492798189612) (lf 7046766631) (lf 7046766631)) (node (lf 8634004080183119200394) (lf 139651667968076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983726) (lf 909828290133966874) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 954857684640038923))) (node (node (node (lf 42334217805837) (lf 139646433148939) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 1144042956669141044) (lf 12282388627) (lf 12282388627)) (node (lf 712777) (lf 128658296356966) (lf 712777) (lf 712777)) (node (lf 3383707) (lf 999903583229689918) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 123151745187880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911309487) (lf 7379562422871689527354) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709957996704) (lf 7453340366678639755276) (lf 123709957996704) (lf 123709957996704)) (lf 3440961)) (node (node (lf 1008911880453079196) (lf 819749693805723692) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027664488512367419458) (lf 8265096218100487585864) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66527500738601) (lf 1044957169273602142) (lf 66527500738601) (lf 66527500738601)) (lf 3506557)) (node (node (lf 102816082649251) (lf 918834384642424884) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 125358553464916) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 111063023747146) (lf 679987) (lf 679987)) (lf 425995)))) (node (node (node (node (lf 548899) (lf 981886979388424203) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 954873077803057204) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 15301640278) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 999900283352629284) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961593105864873607178) (lf 15435874315) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 135802102669463) (lf 7822338321638029361206) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070923) (lf 101166076616740) (lf 14967070923) (lf 14967070923)) (node (lf 3391773) (lf 8560199086184591867974) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868947) (lf 918839882200645672) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 8412697184591615311930) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 101165405732890) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835)) (node (node (lf 55528894308389) (lf 105564659515436) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 136352864600136) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962027) (lf 909820593284137002) (lf 131407411962027) (lf 131407411962027)) (lf 981870486713761803))) (node (node (node (lf 1597603) (lf 112159514869836) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 14227767348) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 9371954915616207143002) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712122552) (lf 8781505954281794551846) (lf 16712122552) (lf 16712122552))) (node (node (lf 1187857) (lf 9150404801462079504412) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 1035927976699150390) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843357) (lf 936830095749414924) (lf 1843357) (lf 1843357)) (lf 3244331)) (node (node (lf 10537361549) (lf 1144030862041055272) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 7822338327135587500096) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1044925283436396580) (lf 57731273252903) (lf 57731273252903)) (lf 3457383)) (node (node (lf 10847144912193109418018) (lf 9371900847131911159852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127557309112518) (lf 123158993305676) (lf 127557309112518) (lf 127557309112518)) (node (lf 13503584176538450182190) (lf 765699907918315546) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 9060401192))) (node (node (node (lf 598057) (lf 14228185172) (lf 598057) (lf 598057)) (node (lf 864788446912544912) (lf 1144034160575987764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 9371981940512506298464) (lf 14295802005) (lf 14295802005)) (node (lf 140204310388927) (lf 7453340383171314171946) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 1008900880973791272) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 8634103147273783115830) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 909815095054909452) (lf 140202833862863) (lf 140202833862863)) (lf 3522869)) (node (node (lf 14966579355) (lf 1117015860944044072) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 125357211287616) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 114361558532176) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 10920940892388331929636) (lf 9371954890327439704108) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 1035944469373567060) (lf 1679437) (lf 1679437)) (node (lf 9372022478413690945710) (lf 7674755346455666966554) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1053936880133685292))) (node (node (node (lf 95118293082253) (lf 1053962166686400523) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461703204) (lf 7379535399074901999670) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794709) (lf 136355146301546) (lf 794709) (lf 794709)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747780) (lf 139646432870440) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200551866527) (lf 8486403096093294919738) (lf 140200551866527) (lf 140200551866527)) (node (lf 7181492323) (lf 7674755338759085572108) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 2617548835) (lf 1008900880973856812) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1008916274136924232) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 909811797191114778) (lf 136904835916005) (lf 136904835916005)) (lf 3408255)) (node (node (lf 8633859947400709554314) (lf 1026920777309929524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 9150639019429028773972) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 936857584882286662) (lf 2023603) (lf 2023603)) (lf 954863185621057590)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 95119165653132) (lf 954875276826345524) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 1117019159478976598) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 7305793448880598712356) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 1144042957541720170) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 8486421108292781178934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698504347) (lf 82473305341964) (lf 14698504347) (lf 14698504347)) (node (lf 3522845) (lf 8781587036667273412678) (lf 3522845) (lf 3522845))) (node (node (lf 8043618171440365453450) (lf 918844280247222312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115221553312) (lf 125356808634426) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108474425541) (lf 90170692108324) (lf 128108474425541) (lf 128108474425541)) (lf 3539291)) (node (node (lf 125905692565637) (lf 8043699245025388494892) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047094345) (lf 116561923440716) (lf 7047094345) (lf 7047094345)) (node (lf 130857656139946) (lf 111063023665226) (lf 130857656139946) (lf 130857656139946)) (lf 1026906486276390940))) (node (node (node (lf 565253) (lf 1026932874555457612) (lf 565253) (lf 565253)) (node (lf 12819226795) (lf 123151745466420) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 9150621008329054142554) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 7674755353052736733222) (lf 1007723) (lf 1007723))) (node (node (lf 401425) (lf 116558702215196) (lf 401425) (lf 401425)) (node (lf 105015911211163) (lf 1144014369366655030) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008926177527169180) (lf 738672811656380428) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3457325)) (node (node (lf 10537312397) (lf 126450683002920) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 9371864829330008408128) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 909818394126663718) (lf 131407277777123) (lf 131407277777123)) (lf 3391851)) (node (node (lf 1035923583015338118) (lf 1035922479141011500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 125358016593996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485287) (lf 7453223280784909303834) (lf 140203773485287) (lf 140203773485287)) (lf 126453166161960))) (node (node (node (lf 221195) (lf 123154631229526) (lf 221195) (lf 221195)) (node (lf 105564995944592) (lf 1144037459110920244) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510272597) (lf 139653010145376) (lf 6510272597) (lf 6510272597)) (node (lf 140204243140798) (lf 909828291610361904) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013723795) (lf 1144008871808172072) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405487) (lf 9150620988537844842550) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479582) (lf 7010528436916257636364) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3440955)) (node (node (lf 8191210140627843104918) (lf 1144039658134208552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 9371999937318829768768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 891820488291565636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)) (node (node (lf 90068884478223274941366282) (lf 9371972904725949218860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 1144030862041071700) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 999889287967916068) (lf 974947) (lf 974947)) (lf 112155286732811))) (node (node (node (lf 112711552966797) (lf 1144034160575987723) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 9150422830154240180278) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967241) (lf 81373256654860) (lf 8120967241) (lf 8120967241)) (node (lf 3211535) (lf 8560181067388035842110) (lf 3211535) (lf 3211535))) (node (node (lf 100066162565254) (lf 100061329932328) (lf 100066162565254) (lf 100066162565254)) (node (lf 9371810785588751548590) (lf 8043699252721969889338) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15369789603) (lf 84672462880794) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 11476967587) (lf 1144008871808237612) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 1117002666804428872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093924) (lf 12349341846) (lf 136355080093924) (lf 136355080093924)) (lf 85765396856843)) (node (node (lf 26941055131685) (lf 918836583665713204) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9372062998708729348180) (lf 5302214727) (lf 5302214727)) (node (lf 135255098540210) (lf 6494001601647080685604) (lf 135255098540210) (lf 135255098540210)) (lf 100061329932299)))) (node (node (node (node (lf 1204359) (lf 954873081225707592) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 1053954470104891444) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1144042956669141078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 7305703377987562766374) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695883) (lf 17046683659) (lf 1695883) (lf 1695883)) (node (lf 12886417590) (lf 954863182332723254) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 747678911399510028) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 8781695125257353756746) (lf 3211559) (lf 3211559))) (node (node (lf 156132597514252) (lf 1026932871938015272) (lf 156132597514252) (lf 156132597514252)) (node (lf 13356277955) (lf 9371999934020294885434) (lf 13356277955) (lf 13356277955)) (node (lf 127558718603460) (lf 107762878152772) (lf 127558718603460) (lf 127558718603460)) (lf 3375461)) (node (node (lf 125355399856260) (lf 112161729380396) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 1035940071327055948) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742821) (lf 130854232965230) (lf 7315742821) (lf 7315742821)) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 116554004594699) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 704564) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9371999951612480929882) (lf 14295916691) (lf 14295916691)) (node (lf 208915397509228) (lf 8560226090190170095654) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 9150566945342316298294) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701911) (lf 909809597496770572) (lf 69825498701911) (lf 69825498701911)) (lf 3244337)) (node (node (lf 6375596059) (lf 139646433148968) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 981890277923536960) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 1071947980712296486) (lf 131407277777095) (lf 131407277777095)) (lf 3244399)) (node (node (lf 26940786663461) (lf 1144008871808516140) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 128656551526476) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485231) (lf 7305676349792728727578) (lf 140203773485231) (lf 140203773485231)) (lf 1138728))) (node (node (node (lf 1269899) (lf 128652189450326) (lf 1269899) (lf 1269899)) (node (lf 3557187603) (lf 15435874356) (lf 3557187603) (lf 3557187603)) (node (lf 6510272585) (lf 128658162139236) (lf 6510272585) (lf 6510272585)) (node (lf 3195139) (lf 7453340386469849055280) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 112155286732840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 9371999931821271629878) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338129) (lf 882806691430170636) (lf 6510338129) (lf 6510338129)) (lf 3277119)) (node (node (lf 123708011454621) (lf 1144042956669141032) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 936859783100235850) (lf 66527500755017) (lf 66527500755017)) (lf 3391869)) (node (node (lf 129204361732267) (lf 9371999926323713490988) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 119860995244116) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007699) (lf 101166479573034) (lf 1007699) (lf 1007699)) (lf 119852807651339))) (node (node (node (lf 7527046286980976582794) (lf 15033491552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091763) (lf 8486367065097252634678) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 10738630779) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 8781695118660283990078) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1116992771199516712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9371806279240076607646) (lf 8043735281518988918842) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442819) (lf 93468555903018) (lf 15772442819) (lf 15772442819)) (lf 3211601)) (node (node (lf 12013854883) (lf 8264961094718503436332) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 9371927884122838220872) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 792723704437407780) (lf 1925227) (lf 1925227)) (lf 837755296490422283)) (node (node (lf 11068262641749675245580) (lf 1053944574500094004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 14630469718) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 8560036937906308562980) (lf 958517) (lf 958517)) (lf 1008906378532012043))))) (node (node (node (node (node (lf 286731) (lf 954865381221548043) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 1053947873035026484) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1144037459110920278) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 855785095276511268) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 1053967664244621323) (lf 385035) (lf 385035)) (node (lf 135802505339063) (lf 8486403093894271664182) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696389844703002650) (lf 909811795379175450) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293467) (lf 8560226106682844512324) (lf 3293467) (lf 3293467))) (node (node (lf 120409073885339) (lf 12482723880) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 1035930175722405946) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 122055858225246) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 125357748158536) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133265261412394) (lf 909818394260881446) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 954848892238331932))) (node (node (node (lf 1597579) (lf 13422911560) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 1008922871206674484) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 8634085152666482901082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456441) (lf 7305766428382346068006) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695903) (lf 954848888547082268) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 981884780365398070) (lf 1531963) (lf 1531963)) (node (lf 1794205) (lf 882786900220870668) (lf 1794205) (lf 1794205)) (lf 3457321)) (node (node (lf 10805813403) (lf 1053958868151468072) (lf 10805813403) (lf 10805813403)) (node (lf 14161600707) (lf 900825484362317888) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 747687708029403172) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 10846928735012546469922) (lf 8265096202707324796972) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 114362699792580) (lf 8634058123372137234508) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315497005) (lf 999910178017755210) (lf 7315497005) (lf 7315497005)) (lf 112155286634507))) (node (node (node (lf 1368199) (lf 1035944471588290644) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681310224) (lf 1053962166686400564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916741) (lf 8634112177562782056544) (lf 14295916741) (lf 14295916741)) (node (lf 14093884496544902398014) (lf 855785095679164458) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 936845490254913676) (lf 918828887084204072) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 69823350956091) (lf 9150593966940080570422) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 7453178237092054122508) (lf 123710025195727) (lf 123710025195727)) (lf 3424565)) (node (node (lf 14966595743) (lf 1026943867054456872) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 119859653066816) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 104465953882174) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 3288670245) (lf 8486511174787770613804) (lf 3288670245) (lf 3288670245)) (node (lf 8634058124478226456714) (lf 9372062994310682837068) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1076488969238724782) (lf 999900282681540634) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 94567328825388))) (node (node (node (lf 80999653353768227677749252) (lf 139647305891926) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 16643981364) (lf 12550824099) (lf 12550824099)) (node (lf 991319) (lf 136354877866086) (lf 991319) (lf 991319)) (node (lf 3178761) (lf 1071961177267748926) (lf 3178761) (lf 3178761))) (node (node (lf 116558702747794) (lf 125351036878888) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911309471) (lf 864793388808405050) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 8265006124671624773776) (lf 864785690750517292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106405347394) (lf 116561655005256) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500509225) (lf 1071978767037874270) (lf 66527500509225) (lf 66527500509225)) (lf 3539325)) (node (node (lf 129205167055019) (lf 954863182198259764) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432077) (lf 126458065109076) (lf 14027432077) (lf 14027432077)) (node (lf 111830139851395718072385586) (lf 122058140024926) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1138740)))) (node (node (node (node (lf 9518817198302440800260) (lf 1008908580441292858) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 96768634470564) (lf 109956934729780) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714439) (lf 1144039658134208598) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 1044936279626416164) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 15436177510) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 918834385313693750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070875) (lf 882796794684669990) (lf 14967070875) (lf 14967070875)) (node (lf 3440925) (lf 8781560015069509140550) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 1026926274868150312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624272048) (lf 8634058113476532584506) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678058756990325784612) (lf 909811797056897050) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440987)) (node (node (lf 55528894341157) (lf 109962706092076) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 139651399532616) (lf 7047028805) (lf 7047028805)) (node (lf 131407411765419) (lf 101166882144304) (lf 131407411765419) (lf 131407411765419)) (lf 981870490002604060))) (node (node (node (lf 7158066364012550996100) (lf 981896874993221643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 1117009263874179124) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 125358956118106) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905708339384) (lf 7453376409769309945894) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 139277) (lf 102265050841116) (lf 139277) (lf 139277)) (node (lf 11585104751532957843482) (lf 1053942375477067830) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1745101) (lf 999880490532716556) (lf 1745101) (lf 1745101)) (lf 3260715)) (node (node (lf 88521223348365) (lf 119852807929896) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 918839882871832640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 792724803814817830) (lf 61029808136231) (lf 61029808136231)) (lf 3309929)) (node (node (lf 100617059360931) (lf 981879282807259180) (lf 100617059360931) (lf 100617059360931)) (node (lf 127557309112516) (lf 9150593979034708475980) (lf 127557309112516) (lf 127557309112516)) (node (lf 13503516619794991923246) (lf 101165808435226) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154631229480))) (node (node (node (lf 1188989886728896516) (lf 14228217940) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 105564995961004) (lf 1026943867054456884) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112082825364) (lf 128657893703776) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203773386943) (lf 8781695107665167712298) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 1026915279751708712) (lf 12013707411) (lf 12013707411)) (node (lf 96111964126363120197550110) (lf 125356540198966) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 7453232280287582666764) (lf 140202833862815) (lf 140202833862815)) (lf 3359031)) (node (node (lf 12819095703) (lf 1035953265466703912) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 126456722931776) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 122058139926622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408249)) (node (node (lf 1400875) (lf 8634103141776224976940) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1053958868151484500) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 747687708834709540) (lf 958563) (lf 958563)) (lf 11543085067))) (node (node (node (lf 112711552868493) (lf 1053962168901124186) (lf 112711552868493) (lf 112711552868493)) (node (lf 169332575739954) (lf 837769592020877366) (lf 169332575739954) (lf 169332575739954)) (node (lf 8120868937) (lf 139653681234026) (lf 8120868937) (lf 8120868937)) (node (lf 3293453) (lf 1044943977549987910) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 837769590141796392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 109963645616186) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 8781559983183671934988) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 2885984291) (lf 1053936877918650412) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 1035937872303800392) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608659657) (lf 90170692124708) (lf 128108608659657) (lf 128108608659657)) (lf 3473791)) (node (node (lf 8633913991695816810634) (lf 12214255668) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 9371999948313946046548) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 936859783905542218) (lf 1859795) (lf 1859795)) (lf 954863182198259723)))) (node (node (node (node (lf 1335429) (lf 105558888153099) (lf 1335429) (lf 1335429)) (node (lf 96768634421388) (lf 112155958018100) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750395977) (lf 1144040757645852758) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 7453250308979743342630) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 8633995060882726027318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 693635715870965772) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 8560289158177139441734) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539877081226) (lf 954873077803057192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 91270203736102) (lf 128108474425509) (lf 128108474425509)) (lf 3277151)) (node (node (lf 94569074278532) (lf 8265060173910305767468) (lf 94569074278532) (lf 94569074278532)) (node (lf 663625) (lf 9150539935839179931724) (lf 663625) (lf 663625)) (node (lf 130857655943338) (lf 114361558548560) (lf 130857655943338) (lf 130857655943338)) (lf 1053928081825431563))) (node (node (node (lf 4630618117) (lf 1053954472319729740) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 125351037157428) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 9371981937213971415130) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 8191264187117543702566) (lf 1007707) (lf 1007707))) (node (node (lf 663569) (lf 9150539909450900865052) (lf 663569) (lf 663569)) (node (lf 102816351084699) (lf 8412697182392592056374) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 765694409420652556) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 720662262378037388) (lf 128649974693928) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 954868679890862144) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 936839991890935846) (lf 128108608643271) (lf 128108608643271)) (lf 3441003)) (node (node (lf 1035927981061849222) (lf 1053936877918928940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9150611993433217990732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 7453232287984164061210) (lf 131407411994831) (lf 131407411994831)) (lf 128652189450280))) (node (node (node (lf 352267) (lf 125353654517846) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 15301640244) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 9372063005305799114848) (lf 5839167561) (lf 5839167561)) (node (lf 140203706269886) (lf 999900284157935664) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 100059182432296) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405471) (lf 9371981917422762115126) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621381278) (lf 7453250294686092181516) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3506491)) (node (node (lf 106113677910173) (lf 15435874344) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 136352327729216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 909834886801080388) (lf 1908841) (lf 1908841)) (lf 3187075)) (node (node (lf 90068884532267570048622602) (lf 126455380754476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124496039062568972) (lf 8412697198885266473044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 792724804620124198) (lf 974931) (lf 974931)) (lf 116553870114827))) (node (node (node (lf 6346382602072256233604) (lf 1144034161448697946) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65425170161703) (lf 7379562420672666271798) (lf 65425170161703) (lf 65425170161703)) (node (lf 794697) (lf 81373256704012) (lf 794697) (lf 794697)) (node (lf 3244303) (lf 8781541996272953114686) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1026920777309929512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9371810785588751548574) (lf 8265060181606887161914) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772475619) (lf 10738647188) (lf 15772475619) (lf 15772475619)) (lf 3260747)) (node (node (lf 12013838499) (lf 7379517379178834346028) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 1144024264971305032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542600) (lf 111061413052490) (lf 128108541542600) (lf 128108541542600)) (lf 85771235524636)) (node (node (lf 26941055131661) (lf 954865381221548084) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1026940568519524438) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 828753601907441700) (lf 991349) (lf 991349)) (lf 100064886964278)))) (node (node (node (node (lf 1335431) (lf 109960223178824) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 13690830900) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 16643981398) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 7453277330577507614758) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 17046790270) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 8043735279319965663286) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 765693309909024780) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 8781650092559614853200) (lf 3227943) (lf 3227943))) (node (node (lf 156132597514252) (lf 13690830888) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624713411) (lf 136351925076026) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603428) (lf 108862389780550) (lf 127558718603428) (lf 127558718603428)) (lf 3391845)) (node (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 1053954470104973388) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 909831588400414782) (lf 7315742797) (lf 7315742797)) (lf 94560953106443))) (node (node (node (lf 11074183301) (lf 116557561380948) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 136347495612468) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 136354072559706) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089087) (lf 8781587019075087368230) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 128653330300956) (lf 14026940557) (lf 14026940557)) (node (lf 102816283967642) (lf 9371927874227233570870) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001951) (lf 1071939184082403340) (lf 53332690001951) (lf 53332690001951)) (lf 3309873)) (node (node (lf 6375858207) (lf 1053962166686400552) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 1053947873035206720) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 909820593149919274) (lf 131407277777063) (lf 131407277777063)) (lf 3260783)) (node (node (lf 2751782949) (lf 8265123224305089069100) (lf 2751782949) (lf 2751782949)) (node (lf 129206509461699) (lf 9150639015030982262860) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773452495) (lf 7453250302382673575962) (lf 140203773452495) (lf 140203773452495)) (lf 139647305891880))) (node (node (node (lf 1400971) (lf 1106006) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 1117019159478976564) (lf 3959873587) (lf 3959873587)) (node (lf 8120967255) (lf 9371999957110039068772) (lf 8120967255) (lf 8120967255)) (node (lf 3227907) (lf 7305793455477668479024) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 116553870114856) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200686117047) (lf 136351656640566) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 123708011454609) (lf 16643981352) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 8486421118188385828936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500754985) (lf 1044946174157324362) (lf 66527500754985) (lf 66527500754985)) (lf 3416479)) (node (node (lf 102815948431523) (lf 136350985551916) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980293) (lf 9371927890719907987540) (lf 13758980293) (lf 13758980293)) (node (lf 1007667) (lf 909820593955225642) (lf 1007667) (lf 1007667)) (lf 119856096297012))) (node (node (node (lf 7527046286980775231620) (lf 15033171979) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 96766956363824) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 7674737355146901635140) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 1144014369366392872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 8412670162993851039802) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 96767090786352) (lf 15772442787) (lf 15772442787)) (lf 3244369)) (node (node (lf 15235080355) (lf 8412535047308448284716) (lf 15235080355) (lf 15235080355)) (node (lf 4899528773) (lf 8486511190180933402696) (lf 4899528773) (lf 4899528773)) (node (lf 61030076801099) (lf 101166076837924) (lf 61030076801099) (lf 61030076801099)) (lf 837755301926486044)) (node (node (lf 11068532859376786292772) (lf 12482723892) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 1144034160575987798) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543)) (lf 1008906381418037302))))))
set_option maxRecDepth 524288 in
private def p24360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174088410f80ba043a08ac05d02290dce024837286eb01241ba4d9f864a3b6a355c0471d4d1a86279832e8cd3050c0228f3681df01140a180ef002a0324334467589fa00ba046c08d0d4201147b58d208cd302ec02d8669023219d2350c08d0d3f050c07a46858176016c33ac0790956058a334c05702760aa434280fc811b367c0468d868487015c02d81d903ae05bc0f98f451bf5023635082251ada36446c6805502760704154817103b21ab4355874d0eb219a434f86750d7606a4293808d1b4e35dc05d814704860bfc0b0812f1a09090e05a81c1044a090c0f98f2f1a09023605a808d1f720fe46d28da309aa368401a8391009d1a863508dc886ef01241bb4dc99c5239746e48e4d19ca087402a8171038202d40fb8f4b03a91a1634281d89ef3051c26b46a19ada1a846c346859ef21a12350c055044a36446c68cbd038202d4154817103ee3d2c0ec46878d0e1a827e4c1c11ca93f1e25e89ae8df31b7c37c467f8eae19fa7e2c2151f8702f41294fc180560d727dfc14301553cf679e81d89d73017c75c4fbd8c1a3aea7ddc4831d753ee605c83f1011919e633c808c9f6f100c0554fb58462094a376c6ed0ccd3e6e18d8f9a835706ac0464f3184423cc237ac7590de93ece02f822b01550f1e03083c68ce7023433987570cce013c00181ee9f6303040b14faf861a05827d5c0bd1f550f2e03083ca9f5b255c4ac85ab12c13eae023822d015510661c684189f53025c05482509f4f184c75d4fa58a06066a7d1c09704a519de33b808c9f4308dc2e446778cee3d6e7ad804e8cfb19f40464f9f83e609427cec093014a09427cdc581076d07be0f781a891df0b1c4774f99807e038a330c2ff04a506ae33081aa8dbb1d0436e4f97814a094a358c7190d613e560658f9281e70114079442f815210ba7c9c04502a203c27c6c04501963e327c8c17504253e3e0658f329f1b050c07846878e321a1a7c5c03b04163e260ba81969f0f19d40464f85817a09320e9c2a903a53e0e21c84b9090d3e060a5822f05f13dfe0528f769ed317dc7b44f7d84820c127bdc76d0da71d7c3694f798e821aba7bbc09304a53dd606082528ce31c0c36f86709ee71ac438c866e9ee3016c05e820d1e893dbe11681b28d4f189431e874f0ebe1d720e6c1cd0d921d1c3534f6d808a3dae06580f29ed318043124f678eda1c363af870c8ea31d4c3a8467b8cf60232382c75f0e093d962fe825b04dd191e30584bd0c8d3d8e12d826c9e5f02ec7974f598bfa3d62799c045029e3cca7acc25b1eb13cf60468f3d0d551aa63ab86a89ec31d3434f4f5f829e3d7614280f49eb71d3433440f5808a03d27acc26d1e1e0ab2368c76b0da13d5e05382fc9eab17f41368f1b0c493d2e3558f4b04893aee2f3863d1d761d227a9c6650c8d3d1e2fb86651e393d1601d80768d371d6435546619e8e1a7a32dc69b0d42196c33086670de63d127a8c67701193d167a2804e8de31d343784f4f82e206a27a6c12f02c13d2e3ac86ba9e9301841ff80aa9e8f1d3433b46bf8cc21afa7a2c00506cd3cbe02d812f1e5d3d0e0c689709e831d043424f3f8eae1a6a340c7590d011bb63ab86ec9e7b1d6433a4f3b86160be2089c05d02253ce617e822f06293cde06580ee8343017c0d04ed980c23b6279ac6610d411cd63af87349e670a1407741ef8d420234330867a834308d40f741998332005c0d0411780ba045a798c171034d045e06981169e5f00e403b4f2d8126025417e4f2b808e08e40b981b29e53012418e83729e4f006401681969e4b18243b4c6450ccb1da4332875b8eb618f217bc05d022d0bd617b80a505e93c3e78786d09e4705f40bf85f49e4315c43144f1f81f6046a78ec6010d8d3c6e3a786c58ebe1b1278cc23f06013c5e05484d69e2b186414d862c9e2718343234f118dc21b3e3b586ce8d8f18cc32346638d8e0c0c33186e49e1f1dac3614f0d84de3b7e31e8edf0d8d1d2e3a585e68e171c2c3b5868a9e1718543294f098e261c6c36b4f078ed61c2a782c2bb057a099c0f64f038d1e3c063a986c69dff00a401585009dfb060c11b81ec9df708d40f54431846607b2213c427012e10c277cc01500560d5a77bc2bb057e017c0ba823503d93bd616c82ba9de7033c0714ec7864a3b1a778c061080e0c941e54eef8196038a776cbc30ab22eea775c0e300520672774c2450d361d5c35c4ee78126025c2694ee5812e029c0b1436f80920dba2a0c5370a8217d2051c09d014600ba771c5f90a263b8631e87211dbf1d4c3b04edd82ee05e42fa4edb8092101c1b74ed988120f2a76bc61509a13b5602486290c2e0dda769c411015518be0a384d282d7185c317416582d6024c0b24ed18c2a18b2767c2531d9b02940b34ecb81820c341294ec98462172a763c061080e0f0a762c14709c2058a26ac40100920e7418e837089a3135405384d09d8718f4180875d0ebe1b8a760c6370766167c75fc4851d7b18f43858ebb8ed61d6a75cc23703dd161e31b859f0766161a75bc5f70c4a14343a7871f8ebe1c7a75ac1ff0d6b18f435a87470ec53ace31b83b309153ac6210842501553abe3b587689d5b036c0884eab9d522f8422c8c029d53117c2358bd0887b10ec21e802e9d4f05ec11981ba950b18dc25c843909092a0e5428a8308ea2aa2542c45f08c62a12752c1a50399) (q (ReplayFast.packedGroup 6 0xbfc0608f970cd91aee3588fca8cdb030419342ff844205c418682ff1cc50b3e060812f00720b3a194cd4b061a030468281431bc50c9e098816085ff0aa435d82fe82df3e5c0b0400b8016376a033c329064e17d2005c00b016e02bc71a8ccf1e2634d2005ce23011a34d46db816f199e00c46c3811900161d9c714400b861a0304005866d1fa2019a6c3c0c11f5e361a0b7c30d01823cbc0978f4d041a3b140b081651c52138c6fd8e37027238d40b783f11e7b015c11182a91e793c4e01c8f129c8b0c347224fe9861a138c0b24fe79bca3f9611783071fad1d66191835681df05c415480ef03b209cc3ac4fe388020dc27a6c1451e993f8639d870f09093f7e7988fdd84e603ca7edc75903b13f6621b84849faf03141294fd58052038a7e9c27301e93f460f982549bc7378c7d7c1431f5d3f3e78883009f9b16ec3284fcb9f9609327cfc4f10a3907567cf81d49f9707cc0ea4dc5861a37127e4c23104a13efe0228fbe9f7304ec6f54f9b814a0582354c0c5085519fe185822f1ee90bfe17f830d1de609cc3348d9481fb054c179400b8552088c33f86a901fa002c0ec40fd855204ec07e4f8384c20afa7b9c22f04a50b5e16b80aa9da7054c7694e558b9617240ebc4f70b3102360468e55011a075c7244f6f881a0dda7b5c21d0a5616ba769c23d1da53d8e20683749eb313c42cc4f53863a3cde206836e9a8700c40578d429bc712b40b44d9184b60aaa046c08d1e6e36446f14f4b805a06727a3c40106dd3d1629e83769b233c846c84f37811a075c69f8f8f1b193c860a28f5c9e2702fc09a83e700f13bf6368875a9df70c741b74eeb863a0d5a72ec02d06b1387e11e85ca9c2f128426b476b9cba0bca0ebc76b0382075a705c31d06ed075e0eb876b011a02d40b88e1f1c1602d40b88f8f1c2e32f2705c171195602d470b41d7811a075c6908de51f1e35da167c079095e03b20ebc76b011a3bac0a280b503ae0b3c705419f9dba067a777c40f063a0dc2775c0bb028a0c240b484ad02c13b3e2f386c28eb31d643564e5d847a1942722c4e302d1387e66f8e1783ee385a10dc23d081e02aa0ebc171043607d40eb4e178436075a709c14f01e9368e3a58da301c6145c06885f5050e189c1514d4380ce3dcc0ea476b811a388c69a87679f1e361a3b2c63d0d0b1ba4181432386460c842fa42cf807604cc342429784f21b3c36141d79e960752046c08d03ae0a5c6e18e45059e378a3aec6650c850b3e72e81711a86088c15482730276076435786dd059e0bfc3568f61034e3f240df8e03054a1864098803f1b463bbc14c42978eba0a5c6ef4763896203a23aec2970eba36323afc0c308511d760a18d3f0cdf032c078429783ae05c410e8297011a09cc3378cc703ee075435681c10eb33d84798466f82e2087433786ad1ec207040d3466f83b2075415481f719c90a5e14b866f1bc51b6e07484b101c519be6c881430cde350a14bc2971bbe36340a18d3f0cdf00e40978684852f075c04682971bd6070433746bb83b21a6c36d466f82e208741398f310d3a1a6c0ec82a91b610a5e0b8821d04e602ec33781c11e621a7434d81d503e607d414b8e128cdf09cc0e080bb02e20874798869d0d3607640ea82a903e607d46da829780760a3e03d84b300ed090e14785ed052d075e6db8e291c2e387c15482230486333c69a81f70162075c34d86b10d7619bc01880670232361c0658f991bf6071c12242439c52385c04682731bb636dc154813b1b0e050c09980bb0446058412182ff0d5e1b7416747578c663d4a0e9c05703a5106605b84188ea701647cd474d8c663d1a3a5c03f1dd51d1e0608ece8e8b18e47ac4743807e065a3a0c6331e25162631a85888b0b18d42c245838c6a160a244c6370911121631b84848a1f17e428745118bf2144207ec05501f901a6029806883ab015c0ea40ff80aa03fa080c0550201019e0298066876b01641da426f8bfa09ba138c5fd04e111162fd844484db17f413641d980ae07621dbc059076d18962fb86248c8718cc32142ab8c720aaa245c6370915121e31b8486856318e415842af8c720aba156c6390559191631986448c9318cc32441d780ae075a289c5f90a25142e2fc850a8a1b17e4286473b8ea61d2a352c7530d491c863a987208e371d7c3ae468d8ebe1a32007c74d001d1a5e3a686968dd71d5c39d46e98dd61ba236cc6eb0db11b3637586cc8d6f1bac35b46958dd61a52389c71b0e251c1e38d87068df71c6c37d46938e361a4a39cc7470e711cb63a3872c8e471d1c39145e78ed6179a399c76b0e651ca63b587288dbf1b7c3a247318dbe1cc2381c6df0e051c6638c87428e5f1c6439746998e321a6238bc7410e2d19763ac865c8c7b1d9c31e47618eca18f23aec75d0c791d263b1863c8cbf1d8431e45e78e92179a007c65f001d197632e800e9de70aa409d8223059d3b6e0238f6e9d5b17f47b14ea78c6e3e0a323c6330c8d393630b8f209b93017c77e443180be10c26d3c05f1df5368e01f8ef2878701841e1407f80b601fa03dc05b00f506ce02381b2878b01841e243c980c20f220ddc047037506de02381b6836b011c0da41b9808e06e20f8c05f03e107ae02f81ea83db017c0f6437180920dc207bc04501ed01e602d807880ef016c03b407d80b601f2078c04501e1368602e8eac8223) (ReplayFast.packedGroup 6 0x22040c1879d0fbe017407d8d6a8377094418a418384f61f4423c888100c2017c3c984a1095606ec0e881830f1e36bc3c1418384be17dc0e885a10c72060c31e8c8505861adc10087d883771f4423c827b11021e4c25584a104be181c2fb86390376018402f87950f0e1e3c3cc84370b32139c75d41bb84be18e402d805d037620dc3bd8cf48377181c2fb809b00c2016c02f802500ba166427384f70376002c3bb85a700ca3aec661848310e51dde3bb882b1d7610dc418479384be181c2fb863900c2017c3c988430fe21294434843701f61f2443d8f590b3221e427385a51d751f2612f85a10f911fc613d879310660194421806100b6009c009805f00ba334c66181d10fe23d6443c835d067633726d7c3b31c91220625688809a070ecc542479580c2017c2d085a50f323d643ca4cfd8b4e1dda2cdc5cb0b3508061878065047e080267ac0651985212e2d48644906b058c6d7480f80b6017c10948098a1a1ffe39186c88fef096413747f18ef6128c250884a8fd312840b147e39dbe3ab23efc4a310e51f663c180fb10611ece3a786c51d591e8e3d18189031e1eca3d1c7a303161f8a3e4c1d119091ebe275850c8ef73fc43cc477780c2017c2d085a5106909ee7fc87770ec605743bd87e70ec6057418684b104f51e961d9858284f7016c011801300be00940748213032e09ec404846d101d09ee7b2827b0f5e1f240c48cf88d9f0ecc242427b8d861b3c02f805d04f61dfe236883e8ef71ffc258846d0fe11dde011801301c63fe402f805d0f4a1dec3bf877704be09bc36186cf0f1609ee12f827a8f4b008c00980e3013600940d98ff90f4a1f7c3ec80230026038c2518ffc8fbf008c00980e31ff2017c02e87df0fd11f663ec87f108b61fda3efccf519ee0c2468147d98fbe008c00980e31ff2017c02e88090fb2097c13786c30d9e20fc13dc61319ea09ea3efc0230026038c7fc87df0efe33dc011801301c6017c02e830919f91f7e011801301c6026c01281b31ff21f7c3d2c7a519ee3fee1868cfb038233fa3efc0230026038c7fc8ffb0fbd3ff67fc87de99fb33d468147df84be017c02e87df04de1b0c7fe8cf599fa0aa467a47df80ba1f7c07d8cf49ffb097c36786d1055a03ec428861304f53fee250846d08b62152384c6cd0e111d8e02d8023002601743b181369ff3026401180f69dfb14d42fa4c858c72017c02e82b1190a3bf27fbc7490e46142a3fdc877059a1fea7fac2130136023c1294ff3802600940ce4835906e3d6441a4ff181f621ba7f7c6390e353fb644985a10fa1060e31c81829fcf1b347f34feb84b63c327f4c4bb090d212e425846b10f53f9e3aa86249fbf08cc0bd81b49fbb08b47ed4f258c6616842d58f24830716840e8875b0da20aaa0c0c181030617d27edc17303693f46049842c9f9703142164fb98c1219127dbc0c11f5f05140554fa5828e02aa7cbc40f06e93e3e1158f8e9f2b07cc7d24f8f840e05d40f54f6789d614427a6ce790156017415f43d187a20f3c6534f2f9ece121a790c29d0c593c4e06180bb19593bce01f80e89cf708bc1794e7980be08d40554e7181b20bda27cc4f91cc7187c2fa4e5f849601bc1094e3787f614a41b34e358292034c07b435f880e0d7a714c58504ab0b0c0e782b880f702f403d424f84aa02541274e239e021b926fdc131062137c61698261057137ae5338de591d2159452b4de389d21432394c7290e39039e076801501cd377e11a82fa9bb717ec3a44dc58822172a1b8c0bf08590d7e192837086ab0d5400c835e9b4b02fc03d4d8d807a0f8418f83569b0f0964366826c9aef1c1c3b046698b3a19a26b6c2c7055d354e3a487390b110c862f7851f0a3a010c19083568dab1b547808f649a7f078c15f4d2189e2164a682c3490a3933be25d848899db13d4279802e99d30b0c1814ce58da21a2a3b3c1e30b291bb63ad825b0da20ac235dc1e305711ab612d82b08ceb05d40f6466980b2015c334466d80aa014c08e466989d61622330c4370915152602d80bb01550e4e00a8196865300f403c42d185520b4217fc03f03390b3e1b386ed009d07560a380c31f6d00d601a80b503960e4c027415589ee164a097c3890722397a087ccef0a5e33a2077c231080a171a057c14901a6043a046c4991b4101a629485ae806f02cc01b83d500d1002e046800b1bbe392469f80c11b1a04c47d7400b811a002c0aa804b016e02bc0778de51b6208840b88d211aee3e3c0658deb055207643568f611fbd03be0ea80ef025e0b3c66f412f9a9603be0778cc7025e343a077c22102e203bc0978cbd1f1e19a4672827305523f6a097c12f1fd103be6828cab04423c840778d5283ab33b47388da51b9a088479080ef1cf1055617f8db105fe002c04681d51fce0552193c14f01e10556046800b05fe07546908327065202940aa80cb018a08840b88deb0552076435786dd1fba1984779432785fe0c9a1f8c4ff0ce90c2e23e84d283ab08840b881d507e2024c09c8153045e015c1858de50cf60c1c35d43f186523482193cd211f2a35da0eacd21044205c402b8fb9065202940498d7702a20c9c73c8e7b07e219ec35881d48a8b15142a485f4865319bc6bb432782e23cf4185cdef07e237c217fc08d05fe343c6e2866d028635b217fc08d00160ca417f832901820c2c0a2832685ff))) (q (ReplayFast.packedGroup 6 0x1d3c7b44c1b88aa306a6a9c6351aa53ffe11582529ffb17e47e0465b8cae195430d865a9ff3185432a4ff188d211ac22a8b749f8318d42ce8fc09fdb179413746ed8c721bb27e0c4eb1aa527ce300860713e527f631c863513f93ede21a81ba9ecf295c2ce8a609e7b04ec79e42d18172091a111c22305a101a61fd806899fb167467e45c5828217123cec13d0f393d3e1178fb683a7088c0e9475387ea1d4a6cac17d1b290c661f68318912b053444a4f3384623b2a3efc0d30fbd33761648740876b05341da45398a723372046c14d011937262c68dc8800714bc0014f1b8bc2122a74cc05500ae1ab274bc4111cd708dc0554e03837e07047014e49856a0c4a723c5ed0571390e783848a9c8315b4314417382e606ca719c2610521387630586429c030b643294df985be1f226e3c55b031616946f14db9845a06e26d7c029002a06726cac27f036d362e0b981b69ad717c42a94d5589e2147a32dc40b046e163c2e340038006196a3c9c1710f25351601f80ea99fb0cec7b34cf599ea31742d18bbc99eb167c2ce8bb490bb0afc1038ef68f8f0e2442e43b581b61f1a18cc319079e0ed217ec2bf05f910c60bd843087c70f8c213488f81b6127417b4837906e070444747e981a63cca2e2c1270fd204422e1c5c301521712673c1e3041d33762f485ef1e4608b40da4c8588b611842338be2913f168c28547d38a5e1f4a44ac49b0221224e2f585f30531223e0df8e00910b13bc28e48818d9a09c23f9c379004200443f984ab095a12a41ab801d002203ac0248389072235523f9c3790fe521ee3128f1b04dd21e61c483971cd521de0b881ee90e708847a7486f8c2a18a2434cfe70fed219e2ec826e90bb0e5c1cd8e9290b712b4088485989d61674286485789de147a42ac57b0af2214e277852290a313a4285484f8d8a09c2423c6c504d90b3e0c68eac8007003400182ce8fdb185431547a98fda1ea2421c619053618aa41fc047008a35c241bcdf9038e387241ac7ff04d920ce0e08d289047011c0228cfa8fe71fcc4298477103d1fce230846510451fb642381a50fd91eb642c87f3034a1eb2418c1c51ac920b64168e411c6614a4721482d905a3a5c2958e98905b14b42978ea290570b243a08301104f1ba43b940a181420244129482185b20c4a40acd45038a34ba401c1c1037e37fa3fdc4ef0aa51fc610e81ee8cb7196c0d447e783e21f8e13082ba8fbf052407847d982da1f4e11381a88fa300640108027005a10f422747cd814e025c0b443e187c21f2e18f83c28f93187432947c789320bda3d1cf2303651e7624081008f2b0cb42fa4793844206b2327c6050c9e12845fe464f8c06181460986071562175c2fb879d05860ba45848793096e193c3ca84f70bb2175c0aa85950762073c2428f0905551e4e2ff86510b5216d460c87930ba617541d9859f0e921ce42c1479d8c0a175c2ff8603182617dc32a8653096e16d43ca47998e721c423cacc191d821e4e2558ba08f1f03c414c478b808e06d401280aa8f0f121c08ec70b02391e0e30d86508eff178c136477b89d6142a3bbc61d05be1952100c4ef0401172627881dd0b2914d625d8484890701d4109447f86820d340174335802a3f020ebc2c90605073601e807e8307018402f81d68017060c40a81cd001507462fe87e2839b200c3de888f034a016c02f8213042a1f9c11f8187039a3ab20c1c1830aae09ec3de888f0abe18c444d4183902a09ec7fc809b0132060c30b861b05fa026c04e806100be226c40187bd113e36542b282cd1116391c7ac88930b92160473341838aae09ec315889b0f7a159c2b28827111613bc28e8349109e1164431400b902a09ec401800b0306074431685350f9a15f404e809b0132185c30a87cb0b9a0bf43e985ab059a399a0e8c27b095a3fe419a87770f32074402f8d8a866b09ec04e809900ba0cd423e80fb0c5a185429a84d91b8e11fc0e8885d0986225223fc05f00ba36e219ac27b066a11fc0e884830eef18b429ac09d0136018402f85e90c2e18542cd4483894221ba23fc09b0132017c7238ed105f90cd62508ed10ff5060e0c1889a840315bc28e41bb8c2213b475d400b8306226c0dd800b09621dfc42a400b801606ec13d820109460cd43c5420183761e2c00581bb04f6080419ac09d0132017442884d30ef5080613d805b004e004c10087c7107e120c41084a5105a019419a835719b9002e0dd827b013a023c02d80270026002c2518201094e1f1c42a878b107e12942418357085220b44108065066a105c673400b837609ec23f853510a21ddc030805d00be002c2408099011e017441a453590a21f1c02f805d03a21e2c07d8db888ff09ec3bb88031ff211fc7f6853510e61f4412f806100be074472481d10902321229ac06100be0174437800b090235aa23fc4b304f606ec3bb880300c2017c02e857d1eb2165c2cc800b0f0618ac29a87c719fa097c31c885110b6215c23f861109d217e475d47838c2a214442a84bb10cd06ee13d81bb0f0e129c76887828f0f06ec13d8ff9013a026425384d31b311e0e3c18869097a21da3c1c4b9098622123bdc0fb1b8d1dde04d84d7804a06ca241c62b0046004c0128573033603943d18d2a837709ec04d8099011e058c0dd4201813a0264030805d0bd6185426b849e8307200c7fc827b08f2) (q (ReplayFast.packedGroup 6 0x361a290c4ef0a4143be12c8f0ca02312dc32a4e299e4a16ac2768e289b0f11e42588be0990b08ac1894c2b890a444c2454a1d9d7a30aa4b7cd87143a25ba615c437090d0d5e5d78c8518563acc62841e5a172005c01681e506ae4042820c4371d653fa600b802d06ad3bde0c38524984f18dc31a8c269cc73fc477b851e987b13bc7314bab8c6a30f24e4c4371fd1265e4e4859f0b42265a4e4cbab0b4e27225edc6370c6a2f6a7f8c5f109ea42e2642cc2b086e2f8a5e9c02901d12f26014843f21dd2d9688482b888af115c7f88479190a2f4a22bcb652082115a5b2cbc917c6118c5b244579706115c6025127897a12ec5fe512588be283a870c61505b243d4785841109a602648705123878e4486204840b2109447e2308a3aa22703e48894a478c6e18d4523511d8c0e18144f44a3f897228fa88dca3d143e29246818a60a23311e4528511791d2159c5094a1d8b4e287288ac2bb057a017c8845113896e41da56dcc3b0bfa2b6c786511180ba017c15e4adb8bca096456d510f955e2a3c1d98aa6a21b119c23d8b6c904b1fcc412510b8c6e30e2884c26704d200ba883c4f503093c1615e82bb00be17b47824f0d8bfa3c3283bd07721e9441616c8310a20718dc3ad8f071d4e122c59783b3167d44067598ea7174530ee31b863518752b6e55e8ab315362b6c87fc4b91d8143f611581eca1c305348704f0585b23c1415e90fb846e194a87cc0a909a543de15c8dc90be943d616c8654a1e71d6c7838eb2a1e30ecc1c750ef84ce13d42fa50ed830e414a84cd0990b3e16844ce50eb89da16ac7148fb8a1d331b42d089de93b7276c2cf85a1133d276e4ed85a7177d439e12b826ca1cb17ac314478f85a609843c750e3831209b270ec4c31c39154e2a98551081e0dba870c0a502a63c12860c2c3205d0e3e31a875b1e0e1d2439c84bb19de14d407c85e10bae16243ab81cf071d40ce8198c40a0cf10e4833502f8c32098486046b3a05e1aca86fc4c3180543762fe90d2987b18cc31b8c3ca1b7098417482baa1b3073c86bc26105d20ae286ac18920a5434e38d86e30609430615d82b90206041486050d1a192047a719cdf105a638ca84ccbbd0b4e27626c0c1991b01196e32d9098a19f31742d289d8908f3adc3a785e3108d43362ec8834a1971c4c748c5a30ec13a16742837f1d2143262fe868f0d2a3c0431e90c78bbe09ba862c7ff1bc542c62d290b0a0bf12ec82f48cd831e063446650c389764272860c4310f1d42c60c790b0a177183485d50bf831e063446950bd898612ec60250bb85921d5a85cc2bf057608d40f64bff8c0218145ff4d538c06181460b4395839e354a1c7c2c305790e1e1ca838f070e39fa85bc5f1057142d60208358928f06244a350b384c20b9415c50b18bfa2eca857c2610c3217d2808d01103d942b62fe871aa1572a145e950a984c20b02853c43917a542965428a22a147169438d50a1895a044415f48c5831e0634462477b9dc21dea808c4f52021426e366909aa13f17ec75e47218e421b9284ec5ab0c12190a84dc5d904d9426616c8bdea12f09846f882d30c320a6c2188290a12b063446a5093897a190a848c2590c22179a847c2c31e3142363ff8270a1171ba47be5089893a17d2719c4311c65421e0318120a10b18543284fbd8ca216a42c149a98c6a26447de89a89f8300ec03f4fbd8b3e420a67ec2591f791bee0c7905287af0cec2cf85fb0ec2197c7e086fb0e420f5c0fc8cfc8f2b0cac3ca4881910218f2841c7490e72420a4ccc59d1331420e27685ab0b05361e2d0859f12d12ece6c3863c939f098416982ba9337273c2d285a31335273e4e785a7176526662d0859f1331420601d8078a0ff0b243b247258e4a1c9c366870720fe09b281ac2c9206941fe2f28444976f167c2ce8bb6a0fb02fc03c507b830e09b283cc18d1bc541de2f68ef48bbb1b2c36687070c7a1774222507585d2187432a4fed9fda1112812c59f2049391e192840707892f7e7238654953f2a7c1648bdea0e7098417382b8a0e30afc837c2b902960442836cee10a1941ae0398212a0d3117c5fd506789861212832c0a705f5418e2eb86c6a0c300ac1e5505f897a2fda82ec5f70bf2296242ac8550a49416e11581f0a0b300a401581f101520f2a821c0a5014e410a82bc02b003203a282ac4350e75414e12c826c8847108c05550518c1a0b24322504f8c3613bc2aa504d8c7217f47f5504b8e0e1c9278dc40b046e410a2e8cf1b0b9e17442c490498f32122a78dc75b1aa63c1c78d50479d7a1982822c32d063e1472821c1f1005a0f2a820c46f170140fe12c8ecf0fed40f61a38200a077116451e5039852640de0a480d3022140d633187f68cb70b6432d50018c664002433c71b0cbe1d3c78088670c4940ce5428c208a9f15b4277854e910b15b44424d779aee1112818c25705752fbe5f784551839153e30b854ea05f3c04138502d8d8609b2815c5ab171140a62d58c48a04f16ac52e502589da354a811c84f0e9d408621b8534a03f130c600501d8fee388c182501b8032067280cc1410625405e1258216a02b02940b44f0f8d5a3c3c7565013858e2c22808c1750a45403e3028a40a01b0d1c2914b7188d211545b8435186a2402e0ca8522a013351c6a886411a9d401e2fb85fb145d40160a080aaa0073c043fb50018e36) (ReplayFast.packedGroup 6 0x17e45d5875b1e0e25744ee8d03137925762fc8bab0eb63c1c31e86cd0d6e2a345328c1d031e3a9c82980f915ba098415f895d039e07fe12081fe940f266c4c58ba5097617e45d5899b0e361db466e8a06932f1d6c783871b0eda182c3238ea7132e3eea503cba1166a2a624c5c5f917562ae45978a0721e2262a503c5f921e21c6c31e875b140e2cfc3b686cd1e0e063c3238ea7058603e487382ba965f12ec2fc8b33165e13ac30584390eae440c75d8997858603e48184835837612cc55f84a717562d1c62085f913361c6c37188352176265c674902e87af0ecc1eb4ba588c22e924cbc461154d20d625e8835132e24ba5aac4bb05720afc16180f90eae2d262eb8486966b43043234ab9966a2d0c5a48ab916a92e9e86785a10b3a2742566c2c3205e2b325c8c60b0c1a2aaa41ac4bb1f8d080e0c786b304051dee31a877a8f5f20d43d74b718c6e18d461c4b459c4609ba59ec1a50a652ce678584111ff1108e20484d2883f107c2114b318f32160a596c26d0aae2022594c4b719d23fe255fcbaf17922a7a55cc43921fd266e4cc899a953f18547904a95a1720afc0148a94952f019c1bb4a95805a10fc0c04a53807203a2520c461148128fe28e8043032d06ee25381ba939315cc43741bb896612c40dd8a51145a17ec52390990eb63c1c88d49c181ae03ca4d2c61b0ca5265e845863c88d33c1c24341bb894e06ea1abc01717a506ee1ab81bb21c212c41ab81bb096611a44cb89c121320c845d58843187218a42ff8bef134a096456c49c1975627042588357037611a442189970bfa167c3ad863d1e0e1b3452989c907662a1481089bd127a435455a49c988aa26be55389af21aa24ba4e0c4b106ae06ec234899721c227024e1c6370c6a2e9a4e0c4b310862eac4e08bc117262a5c5d3860d04b242644d2c4370bfa3aec3ad84e71e0e26944e449c1896642645d585fd0eb63abc4e086170c5111a61ab81bb132e129c25884b30ae615b487090990bfa2eac38d876d138628fc2fe8a5308d22dec8788b8e94a72fcc8788bdc947f2dc45f549c3977a27065e28ba921862eea0ddc4a70375264622a8b7283cb2f4422e8b6683770d5c0dd84b31792265c25881e50fda2f2414e432188c22f3a0f2c5730ada42642fe81e50c6a18f436683211576270412c899086430c8459d846916510c862fe86350c7a1b341908a3f138626ac234898e947f2f9c2348b8893870ecc2fe86350eb61ccc3b087130c7a1b3427690250b0616a48428f0b096e0b0c2428ec30bca07d41364321933a2a6486a891e83cb442c84c85fd0c7a1b344ec895921aa2b620ddc4a7175607944cb85fd096228fc0dd84ef064212cc84c863d0d9a294c54a8abf1386414c0c48944952b13bc52985fd175642643b08713178a2a361d9903294a72eac84c8a530bfa1c6c3718abb03ae2d1a529c5fd21321d84389871b0eda2a344d2c0f917d906ee51f8bab132e17f41ab84b10966294c4d28bf31882426421b8c690bfa06ec12c8ae0837706ec57049a58bfa294c5d5909909621d6c399871b0eda2a5461986090b5613b432285850586073c15e80f913492a561c784bb076642745988cdd1529294e5d5909909621d6c39987610e261c6c3b6826114a603e454f8c4121d630ca54fca9f071e12ec4e483b3213a2e4254fcea7174a41045ea49a58bfa1d84389871b0eda2a344d28a9f04b22ae45a28fb716792ae616490510c8e16ac5fc4a9f95722a9c25e909c934b26945ec8b39153e3c92546c38f139212ec1d98b2d19ba2a325f6c5fd0c7a1b34731851f145f095c83d432186ae13bc25890af0966294c0828a2f09de42bc2588320935b10c44d4c28305710796253835709662fb42b68573132e17f425881e504ae426431a8f0c9323438c4a041e5932203e40f249918c6a42643b08713132226a45e29041188126a660d89ac932318d43b08713132230fc6284991983626a44c883b3134931c615f8ddf057531464e489c0987f18d43ad87330ec21c4c71489c91865306e5f986350eb61ccc7148be697db129c51fc4b32132265c2fe84b117561c6c5f58a3f01f22fb4637876d183630fa5f6cff106ae12c45f64c3f95b233745a94c1b897630e25f6c261217242bc5f1c029005a10fa51fcbab0ec21c4c63789c91871265e1ab8a3f132e2ebe515810721c1265e51f84b3132e17f462786350c7a1adc3668bae97930ba48174baf9696272c4a581890482414c0ff90d9158928fe62a84b3189e129c2588a3f17c1294e1308619217200b45e44a3f8bfa30a45d6843721be3b02517c885068210fa515c2d91e092896319863518e1192638d876d0c91276e20483c483cb079415f4357894e0d5a4b7c6350e350d5e1ab896f149612c45128459146525be258835712de28bc2598a2114a6401c21b8a63147e3b024b7c4b306ae12c480389db148e12c4515846b12de28541d987610e26429256dc4b71f7928ae258846b1455276e2588a2708b228d21abc4b31b0e30fc61d89db0bfa1d843898be3086e2fb45d7835715b6436c07c910086af2ebc2588c3b0bfa276c3b0871306ae03e486d90ef158d2ebe5f18bed086e17f45d784551876276c3b0871317460ecc8108c22975f2ebc62b90bd1d812fb660d8c5097c712c461d85fd13b61d843898be317da2e5c1d990aa82eb05d487e4d8788e6)))) (q (q (ReplayFast.packedGroup 6 0xe747a94e598b1e3e82720c4f10b2921f616f82a290bf21f442f4e298586404243ec46110f9389627b87669c33209c48542ad84b60ab26efcee1113d361e31c825b0bcd360612f82c504f1354e3b381e3216d340e1a4820085a3087c16842238276088a67ec58f1e352c463198b10963b18cc58e4ce98bfa4172638c6371f7520ce0df883298bf185c7204c518bf2428a625c24b049202aa072c0411df2039261fc6150ca208f47fc45c18c36170432940ef81de195a61dcf1f1e063d9261cc653046e26ec15e80d9022130ce17182e101552d165a2890a985b31b42cf8bc2983b085c10a824903e1306e25d8740981f37c416982070625302e036901697ef2eac1284bef84b60b1c3314bed89e60d1428e4bd98be217a4149454b8a9617d25ebc4f50326147a5e9c09520292f3e017810522292f260a28c7097830a342fa4b1d8c7218d458e4b118c6e18e45884bbd8c82381a5d7c05d00be0afa5d5c22b046216525d4c0430a392e960a582f6872700a41c94b91846a07c2596c32b07850c9e14a83270521198e331826c865f17cc2f8832e94db17f48034913847206d2485c2c70605240630f8b3f0be923fe1638a6c91e323fc48582c5122523be48088ef11e1200e59688031bed2d5623c910c968f035c2fa4b3f84c62cfa596c1c716592cfe132802e8853100c214490185920b344804b37847606d2157c2c70d8e3dec1574b359cb2070471246ed8bfa1bb2537c2c7059229ba599c2c705552cbe23681e4965b200c70c4b27808203a256ec0cf01a217d2306c6010c192b360e581c51c311ece3d98f6895932e042388be0957305c479e4a95929a0694625493d8c0a24f2549c6251ed2354a010c4a7095a13c40f185950b32102c25983c306560c7c28e8add00423b1c5498061157216d454a8ac900da084c7e58acd0bda3c82592ca1f082e284a55cc4ad09e2078c2ca8599081612cc1e1831f0a3a00847638061157222145924ab98b96387c04a8ab905792c962588b2504263f2c1d38456964b12c409682bd1c3e15bc22b4add83c6098486b84f91c3e0ae2566c3a70af12b2615c8abf8c9a17d254ac5bd01560bb454a4abb8c46115a55cc103025a02ac11882129527129c25981e309e216642ca840b152601841e1802105ae0af408180ab049204b410942d785aa0b5a55bc4b1154312b47554a9582060af2549c06d0496084a546ca9308e22a32549cb3708ca2c92546c45b164d299620683ac94c72fc422d8c1e94ab159446849a388e6119c4d14a4b88e6119c5e84a4588e2284a521c09501260bea197c32f2211158e2b185651231290611782fa922315944884a3b93be063c5334a1b88d21d6a306c60b0c1a2aca37ec8270c891bd637a86fc940f182c26184391e5e190a4f5c4ad0375277617681030575273621b90a693770bac87d82b8936f1e64759498b8592262a4d7c45f1819269e2c187990911266631a90f2932f43342864987820e0aea0ddc4b10375067e021819e8e7715944b043d784b2183439d41ff8c3e1e3a0ddc3d703fe06ec62241ff83fe06ec1eb846b17c907fe1eb81bb03fe318241ac0b908350f5e1eb8eab03fe314a1ebc1bb174e20d423588350bf207fc2538c3b07ae197c78084551376063c13843d792e6292c53183d70966288241ac1ff1d562fc2384c70908891a1623486c2871f2cb443741ff83fe06ec62281ff071e313a1ebc63507ad0e3e0ff89cb03fe300c0ff84a70d0a425c31a84eb21c2261c61484d10376130c1c7818f106a36024c3c5f9185a261c4e6498b8c1610e42618f2f0d8d1fb61d990668d0b07fc3f684a7131640bc1618b4b18523154601860b09861b1c34287729317265c4e549879592301c4c58a548fdb1fb4253810312ba0b0c5e481ff132e13ac31a85f912da26fc4c3897d136210e44de86e50605265e27586350bf22b146148a511806262e0c782590872184c767905292bb3fe459c84d28fdb12c45e48615094e13ac2ce86350bf207fc54a82570fda197c780895d04da063c4df897d136210dc4de495d934e1bec55047ed948627ac51a8a27086e3e9a35bc29d0fd915fe8148c54871f07fc5284321831e1ada0ffc1bb064207fc2308c0a83ff06ec0ff90970642129c55f895d14ae2e445d584b10afe17f482f838f131515fe2598998871f0e3c38d876d0c8615fc4cb8c0c93172fdc22d8bd692bb1184607432183fe25744db84a70962262c190846d179d0c8622a8320931717e4319859d0cbe13ac84b898b071e265c5e88ab1086e33f24c5cf0109d617e484b89af0c662f744c58aba936f2afc258846d136d26f612c86130e7526de2308bd4933712e4610498b84b2184c82a495d8376257425386330bf22e9c3ad8f07223e18cc2fc84eb149228f421c89970a69257655f8a40906b38d4079802904d242e235bd09512e907fe25381bb096607fc4cd8abf17562d3435b883520be25744c585fd14ad262e38d90f10eda302c66e8acd0c8d25764cd8b9b1436182c2fe875705860b248178a92906b2ee462f8c0f14b610e425c85fd1d811ade6188bf720be182c52285fd0eae0b0c164902f156d07fe0dd84b3157e129c41a85f913362eac4c58a0712ba12ec878871b0c7a1d6c3b686b71e0e33744de8a3b155e09845aa81cf126e26dc0c781fe937b17e438d876d0c8e0b0c8178ad892bb) (q (ReplayFast.packedGroup 6 0xe847a34383809203c21b4c26501ae2f021b3c0c500923914651421b830207c20a1c4f70b1e1542024cc9502863262004c20704a10016024801b015639e410c8239045e327c64e8ca100ae05c410d81a9016a1fc435180050dbe0e647b58cad0b02002465543178a9a1efa168cc9b0a0e1f6210dc01b0a5a14ac654821b19650b2e1548100848f03545a3421f99563c8465441ef9eba328a027c0b7009d07561448ca282730a0c651400d8cfa07bc37c800d076d02e602b8876800b020c29581c310e61a8c36f80b90b02001465540b9858614ac00d821d1ed616b41fd83f307fa32a46568caf009202e40b88c9f046a075464c40b98a56070c10e81a90d461cc42b58f1d0ee61ba47b086bd0606091a002c1390112001420a800900d33c4c64c4009880e012429581c3043a39e464f88730d463cfc36f86670b5e15f472383d9006a329a002c089195a001465480690172002465240b9827e04ec657849b192d01a619284071d8e0f2c1e6857d08363dac38c87008013002464b813d091a32ba004cc950fd2328a002c317000a072c168400583960c5c2948383043e02e41f78c7518ee091400283670de61bc439787190dfe15a42b580690b622cd420e8c510eb61db439986691ea20b2c2608f1c800b087c05c8317048a14a41c183ef001200141b486f30de21cbc38c86ff1ea215ac2d88b35083a0b2c260874c800b002410f80b9062e0914294838307de31d400286ff0e7a3d4420e85b1166a12fc30582cb0ead001600280b907063d6a18bc5290706087c05c83ef0d7a1ae436086f10dd61c0c71b836900d216c441a841d062e0c6c25e857d079a32ac4ed8cae855b1b54156453b8a763bf2431c63510c5243e2d285a3134123fe53e8b19058a2b5a0fcca7d05920b1c53841f591fe07e40fa8cb891ff32d40fb8d7c91b312cc07348638c6e18e458743d187a23562421c8431aba0f4c656484387aa0f3c655481580860d72407c04101d51efe20783768f7b0afc0a582b8804f205401381c11a751ede6fa8da48f6b0b2447f476396162ad41628b428c572364462890e87bf0f7c2468fba8b37167c4cc439d873a147226bc7610d26046a00dc01b08ce218a0ebc1d719b912161d9859f16621212013c1c5039634ba00dc01b013a009c44d836f1c9a0dda17ecf090915093672a85968393096c5a2401b8136023c44d82fd0036094c407401b8f7a006c17e808f013609340e481cb002600940cb84d71bfe0a246be401b80360bf414e44d78136023c0098025049a065c6fa401b8036026404e808f0136135c17e85570136023c1298acd0f790bf62ab884305fa09ec0b5800a85fb006c04c809d011e026c2ab884309ae008c009805f004a017488882d905fa17b42f88d6b0c56166c18383090b9a1d8c071880f032e37d43db87bf0f6a16ac6924df5838a072c0e48df4a12f18643144d6b8bda35aa283cc9b0a0e329a84ac05f00ba0ba48544f8380be01747c1459b813a026c030805f0b35408e2b2818d20463da2135c02d005609aa39bc59f0c6a17f421c83b3137a1cdc2c1508b8c6a167c38d5089841208bc15f814b015538862b28e20a0f741ec0ef8b64a0f700bc08691149c933924109507789e200ac0f182690ece3d6415f840b021a0f0a82fc05f00c23d62805c353201541760f18ce720ab08547a5c0bd00f1293e15b85f48dfb0b1c37e890a938b102c70f496d8c0e3f9c82948e591ca293c0c5896c928f010c7a5835a919b23344a389c4a0a3041c4e74ee98b4a3ba2819c1e31be10eae1d583ad20660f961f28328a09313a47fb477b8b3a1dea820c565181940ce05f83ac8b0f269c1d985870bc241224d3c59f0766269a818c4f70b2940be0f181e903351ece0c687b2967b184459e5029828e050483b5025856e023487b502189ee16d42ca501785b20c3a774c18f108d397600b8e5c8e8b03ec3a24e21831a211a702c5b5210937f630d85b50aa136966d281c1037e38126d2cdfd038e388242dc4a110b52d4601d8da485570b3412f82aa8d9f10e43674895a1120afa06cc1e3057a0ae42f880d9112a1662058c1fb01623ba2574c6bd048929f65a88ae9059a29f2001c3fb0005404e2e185c708221952808c23703e1360630881a51b010dd62008374969312ec7578f071692190a747cc330ca9075e41381d69d1b17ec38d4e399682404c6104e2f9c5e38e4746852f1d3938be7478e2f0a5238ea747c52d0a563a3a803c97f200e257a52cc95311d6063c46949ed8312062c52c497fa022405c4a8496592ca27b40c4897e92cb06340c58964a02f15644ab50118abe159462c500798c2156c63344d789ae02aa145c1b9036a0a2c7914ff1804e0d627eecadd01c53f1e76e82fe9f7b06040f54fbb88121f2a7dbc47d02213e9e0c08da69f43024c053842a9e77005479d4f7b82a203d27a9c05700aa330279dc02b06b13cbe277856d0a3d08ce0bd823303653c960dc80a501e93c86203832506ed1f6629587d90d461cc42b44f1f84623e8c76445398a723f742914b358b4216ba2d9c3fd0b65265e11d81b8908f211c2ea8996908f211c31243dd8bee40021b8c3dd06e12b365668b349e37011488a80d3005d3c164ac859f123d2efe2d18bbe83cf079c0ed81ba9dc3051479d4ecf8252044275dcf23036d3a9e6ca8377152e00b414581b69cc7) (ReplayFast.packedGroup 6 0x37c416980d31fbe0a620cdc33b113d04f62ed8eb682771ffc287413997fe193c61441018056006407140ff80c210247d240c997f212f461240b99852449c62040b7829a108a05ac6190fbe0a4a056c5e91a09022e76f90d48113078c2cc4085877a1662041c6370bf62872034c5f10bd20a42027c23d1f5d012e0668ece8093170c2e5840b0b31000e0018c94806b123c0884033837e05b4019804f03221a64335400f9e4606d2004c22b00110036278852280070e0c0018c94800b1eec33b4003805600146598049035a00340028cb3047632740018237193e08c465081c11e6209cc0454003801a0014659823b193a034c64b823d194a08dc64f82a902e208c465080b5000602a402a800f019200ac34e8f610d361a047a881d902020fd42be8034809300340028cb30476327411b8c9f02e208c465080b5047a329405480d3192e035c06a800f0a4e151429d8ca91962070c05c868703510016001800d01a6325c02a80d701aa003c0028ca1045608b464f8c9d00921a74025852710e6071465880690a8232a2034c3fb1f0e02dc0348cac8097012434e800d000a32841168c9d01a6325c1158c9f02e2000c02a800f04323e1c0418ca900961f4a041c00d015200ac1bb404981a6325c0068005194208bc652822b193e0aa41168c9d02e2000c054800f019200ac34d868103b204042be8581006b11f41e58caa800b001464e8ca30512022a002c1c1016a00d465783fd000900d605a800f00560054014804907e60fec10c8cad1952149c7a38e6307320de46538cb1006a0b4433586bf0e5e09147ca8568809302d4002c00301a6325c02a800f001a02a40158049000a32a42978fd3035500161bb836f0a4e0de43394003801a02a404a80d3192e035c06a800f005600740118083011204f409d8caf193232947698f4f047232cc6508c9d038200146548389000500160248005196215041bb406986ce3262006c00d03de3292006c0d3192e015406a800f019200a4161813b010a02b40348f41001a0fac2078411081619f46548caf19561be4240879d06360aa407f83b6801b01a47a08085015a034c64b813b058604e464e805501ae035400780290092066c29385450a7632a465881c50172327c0ea81d30afa163c6578cab07f2120400640b98276003c064802b02e20aa405c887302020fd434e847d19561a6c1e5857d03b1074e0ea858d0b6a17d470b828c833701a47a08085015a034c64b813b058604e464e80d701aa03240158029033608a40e98cab044e075476c8c9f08fa0b2a0e9c02b010a08a43df8ca9015a034c64b8055001e04ec09c8c9d01aa035c0cd867d0df219ec35880690dba3d0416180c9005231d418d821f03aa173464f863f0c9605c4154822303a617d479e810104ee09d427385a118e1087e024857d076e11f414685f50b1a087a146c64b09b108a604280ad01a6325c02a800f027604e464e802b01aa035c0cd867d0df201a47a082c3019200a46578229195612043ce82a9193e07542be83b7063606b2114cc97044e0f2c25283c4844f15f42c7821f9572327a0cdc19b195e0fe40d6c7bf1951066e3df8ca903360fd46554069810a02b40698c970276015406b80d5001e19e403483ef07da32a465585451e4101a604280d3192e04ec02a800f015a19e4011801d00920fac03480aa8337171c2e5858b0c9617d2056c01d0046012405680b701561014656408581a6325c09d82c30272327406a800f019200740118029009232cc0cd80ad016e02ac656840108060ffc6548caf195614bc3208481010a1cfc37b85b30ea603fe2be81d5193d021605b8cad080632bc1ff8cab090202147a0871701fe131408c84db1dca32620cdccb30336034c64b8055001e04ec09c8c9d043219f437c867b0e323cd401581ad195e087c297852b195232c47908373073232ac1cf8cad09020c64653421f8c820b0c09c8c9d01aa034c0078029009216cc2be81d5193e3f4c3c941ad843200ac7b78ca919463dec09c8c9d0a5e034c64b8055001e04ec33d8f350586035c06a8015005209cc1468793035a06ac2fa8c9f02da07043f38c9b194213c48178f8e84330fec1fb821e833701240cd861f01e9066e2938cb301a6325c09d82c30272327402a80d701aa003c064802b002a00a42fa84f709de075464f82c102e20aa410c81d303b207cc2c08cab044e19e405c8f410202066c23e8c9b1db2062c65786590c822c5a113c02b003a008c02483eb07e60fec1e28cad1952107c7a3421980aa003c06486af0d363d047c3810107f60fdc23e8ca91de232aa0eac2bb03e104e60ea82268117012407a400f843200a400781b3027232cc00782650452022c0f64229801e086401481b48273003c10c8029036608a46528139001d089e01481b283db151c2a5408b81ae3252007c01d00463274112821d194a32840078f4f1931003e64e821d19420894652821903da003c7708c98801f089c659840b1956103c654831b082232bc00e8221193e08746508225194a022c04380c90056005401182a722120ad464b84810f3a1a0c34486f9076e15f442e8c9b02da003a0f6c2271966102c655840f19520c6c2088caf0442327c10e8ca1044a32940438219019200a42dd81ed03e2081c15382b51936325c0b6879d0d06003e019800e83df01240f78c948733))) (q (q (ReplayFast.packedGroup 6 0x96c43d481d895e20725a3c0951d992d1625487fe82c3025c05381609687040c564415b82b6055c3178011020e0af259fcd8f038e35fa59ac4cf0b8e195a4eec4cf1591261e13082e913ba261c4ae4b318bfa3af2597cfc5041d1dfe5bf845f16dd1c862f785f30e410046008877e92230044488449b8022126a15bc011056d03fe00880fe965700447a4404f8022013a591c01121112c66008907a920300444804b17802233b2587c0111d1d2bc60088b64959300446254ab5802230ca50ec011179d0cbe008832e85af004416b499180222cfa44bc0112211217e008911488ff004423f484d80223eca41fc0111e991526008854881570044055482580223ac2017c011005d10f6008843c90470f8448c481f87e21d9a40ec5a316c115566cf85548fff2d9c22d8b728fe706342748259212240b23dcc7ff1b8d08d60f89011046a194a3d6c5eb165a21dc7e6442b817e10aa3d4c1e3216e02223a6c07f039a00ec00640a1814212843a68b8113222d9a3c1c5f507e300441f8474d89460282398c5b51c49091e17585bd0ca503a63a68730814318dc5bd40918b6a1e0a022c6371d7d007e0608ffe803b091c078401190be12a43d480450fe6007c050829b10be007400880e910461eb422d80910ae220723d6c0a1103e39343d647a9803e0284022829b10be007400886290c2e1ea4074809108b61eb44114045808a217a3d4c4a910bd1e962cf87a48143217c254889708e6213204fc63707e5011e69781bf1a51011600f8011008a340400e80471ae902463d4801f003a0044411883f008f0574071401f803e027c0488161095a217a00fc8251592287400f804715e22ad2023c0a10f72011c0ec4af185fe15cc1524aef837e360a564ca1d054a425c14e4ab988fa0f0a55ac04519ed29f673e8e2d0a5a39da53dc6370cbd29c62d184e91bbd28760228a1d1aea027c04884a902d12876022801d0022286e0748d0093b7276c7044a0b8c2e18b24fdce091bee276e2978e10937b07a415f49b78b26166411b8fbc8d3b08d434e49a195de105c57c499d868e1472137c5dd04de177c2f28d76933315cc31448e5919a2392488c05d2009227e25084a9087d158e2b18b870ace2542440c05300b2331a43bc49708122cb2439c45917e5219e4f0824116b1217612089de906b188c41a485795be2d5c1628b1e89b3194c26c484b88b211ac4984835969a24445ab480f863e0d1c72083c48d7313c435c841e8ff7351440785228fe3022420587668fb300ec0ce47d3963e2d5c53381c918e51eee319863916451ece7558c53183e11545f846ed8b461bb23d7c4ff03c216523cec1e304251e4e2fe88808aff15fc627477f80be3a5a38cc4e9031a1c623bdc4bb09722dda3b9cf9305310c8619088ed0ed7062c0c689748ea71d4c22d847315651d4e54e846715491d365aa846117051cfe2ee826e8a1b1434639473d83c63902398cb5516ea11dc602472f8b4a168c4ce42cf831a0b3c2ad90c48993187426486548e430d9c2aa47198ab6143a363c60909761b1a13cc2c504f20c0a38bc6370c7227ea381c2c51f9e3602380c5f90ef51bfe7848cee8df317dc43346f78f6a2bc2379c0131fe11bc62b788568dd72fac2cf8b948dbf13b459e46dd88160f0a360c59f143d1afe015801901d51af657c85a316291ae62dc8154873b0e841ce468581f61a147b246b5a192046a358c5f1001d19ce0c686728d5f148c1cf851e8d4f31bc2ce8c628d4709f417a469d8bda17cc10d469b8c1a184c57141a984ca06a234cc60b21251a262b287b287af18cc1eb468789b604e2341c05b1f551a0627b8dfc86e30ffc1b8422788163962091c123044d19f60298f52822f052408b43e5817e0f9233dc63320fd19e61758c388ba318dc2e84677807e368a339c59d0f5d17762fd85dc87af17f41eb466b8bfa26f2101c5a50405199e25090a08b7f2dac5be84bd16f1126e2c98599081e39aa095c0bb065102de24d80b6806b0534066812b006916ce1c48391072e39fa2d8c5e90be2087a2d7c239037116b625e81d6856f0adc83591088b43185c2a787fb10ae08ec0b94581875e382c1d6456b9b8e1c847be4185836206122b4c0fb143515462748b3c8a9705e428b82fe8a8b3fbc3a7450d98ce16ac63640b1837a02c2102c0650d6a0812285c1890316295a283c5b502a9131627b84fb03e113062d3871a897f11cc5ea441f8b32164c20ec2370b95106e23d841588ce11cc5b141fb965e2b220fac1fb03ea32da1fec3931a890fee0608168852b42346f1400f85260a5411c800e87ef0ecc4db858284f33c4413c43f58c0e0fce2fb86a687df061c75243e1831a06ae2fe87490c7a1c8c36681aa87b3139c2ea83cd909616521e5c2c70c8d0ede29f89968733186c26685bf0ca10e0e2ac86031ea90d6e020905706b507ee03181f51af607ec6c4436780ce0dba196c0951f350c6e505833b14190b4630d865485971dac32a42919d8e0a441d342a9858a0b34595429187fe0f0a146c0a71fa109de32f85db0a1509d60f19077004241c2122c0cd022108a601c907c844f03340a08110844700e403c421f80ce0dca10cca6f14f507be2cc821508160f8209dc18d027609c20ecc1d9038e06fc6eb41d99ba207046e741d3856a0ed20e1c1e3042906b619683c883571dfc28641a9939e) (ReplayFast.packedGroup 6 0x18dc31c8b0c9b132eb42358b94814713f45c280a30b95361e1dd8598986f1cbc4e885a7176903260648c370972305a6c1c0c91899355e1dd8f5887370e6c6c14d1d85ae2e42421c7cb083d0f4642183d11aad0dfe68e837f1a3d360e1c883971d0d2ad611c828a81bb3d7c06e40ef956a03ba6c0cd15037e345a6bdc7df04852d5611983b71c8103a65aa80e8971f2e3c5c54b5596aa35ea024c0490b2935fe6cf853d1a412fde0608bf6970b16542cb806107e11dee1aa85b282c70254052816282eb081c0ba475786de16ca2dfc7570b7e1dec5c2412f87220e2409781c71c2935ee23b8465180935de1a784269337109c2d940b9933602e26b5cf631f2e42126aece131ab33dec32a4b8fa0562e3a20bc417178502e66018c55098602e24cdd127133602e2216c0a91ead030e061842c9a7708c42e34d2f85d21322692c5a307b9341631282778e9e1d4438f82769973017c02d8ff4973317842224b618c720fca59ec05f00b60852507c4ed0b562cf2506ca0d08de118c5114a0d941e11645064b5d82a2118c5b04b5b96b611d42318b9896b72d6c22f8b5c955f11d42318c008d831b041f94a2788722de247fc47f0a4511ce23988ff08ce2aba47fc4730c0e1054312874f0d8a23fa239ccb9082a289c23384730c0e21a45114a27895211e42398607082a34144348a269a0b11e43038635082a18943a786c5095e0fd42cf87f71431326e0c69052990309044dc4c77842a416c10b4bff8c6a0fd24b3c1c11bc12316462862b0316259a5b4c0f301ea38d470980d5005202940ea4b678ffe2da247fc7f714c1008e01188fe910317f4845469d85ce2d9a34dc5fd1b0d112e302869a827b174c09e40d188960342056c573015915a602a888085670acc34e42b5856a4092058c21d01610a6e31c856883df07bc2ca40b5853602d213bc5f904ed2c8e02d8b228cf3029433c45a18ada16821fbc59f07ed04f631d813c96f317f48484b19a2223c6a0e8c63903a12bc68888b18956f444457847218bd61c8241fc04106b90bae17682eb107d19a616c881c882b2adc20a420d912219a4444407b841a01ea5b8d0411271249630388f4882b24942548873124a12a45ff81b1082a2dc481e8c6f16f22fac375863521dd2de60d8841516e2188c1518c6f04b2039c640845916f131be2398aa296f33c3481e815096e32f2c2b28c7685a30b641684925a2323aac2578b79082a3aac1a489251936155c6378b711a0931be6378925882a24945bc4b7189462dc2682c5f70c7a09643668ef704d933b6562846b154503be077831298df06c463788fa998f06c4567856511f532e62338ab0996b117c49c4cb188be2ac263ac6050c0e2aaa637c55f15a505465d0859f1831053e0a8814f0ca923fe015801515e2217c0ed8109015507e60fc88fe8abb180c2ae40c9819212ec80f4c4188f2313239fc25906761cfa5c0c0f90b35157630286071559105620a855c8ac731041074415882a2e042b1855709de147c0c38c6f014217dc88b8c751961327605d821298eb414c3668c9d0c792e0620a84a9170131be2778c74970311d45c04567817e420220ac4150ace31ba58dc6390c6a2c6a659c0e7000532c60d88a88801f0a94007844e995f029487c4cad8c0a180c51c4cab8f7e3dbc3284ca99c823d642dd83c2845b3f7c1164ca788e61baa652c61d0ee61dda651cac902be0c4a650c60514452ffe63b855f17fd327e0a882989937326c2af8f04993b2e2c2cf8b60993731942cf8bba97830d145e04c75869e14725c0cc75170119963328698993309848754c97943e29841d98a48836306c464ac4a9149519167d6864481a303445934c779252116449c4c6f88de24a20d8c1b11712157c624845f18252e2623c846712612aee1a48524819702a41bb400f8bd217c42f7800f019603c4052814f18dd08b60da822d041d094618880c104a128fe04a80a9085915762ae89190abe2e222aec5670aba255a0d8cb83036224966818eaa9097212c49241b1970613bc00d855703622f5c28e8abb17da2f020d8cb8309de187c2ab8c771e4e154c0d88a3e98ef2e0c27785570a3d2f062778353178131d62b3894a98e3025c2c04b178036155c23f8b170a3931be27a81b500d1312e0da8b370b9131068408212987308b41454431812e029c0b342c18c3a435c21882c098673bfc56e4c258c3a0bc426786549797119c2398bca97ff11cc2338bcc97ab167c1d99082979f03ec2cd4bc1887a2402492c92308be2492177c2ef01552e1e17282e701551f6610787d9042521ce81d8467144512fe43984be97071f9c2b2846712712dfe254892896fb1ddc2088df896f709841699039139d2de63f3856512721f9c2b2845f12952dde23c846718052dd621c8684840b169c10247e788ce3032160c26105d241d414c84cf0fbe03c416080290fcd2dbe13090db05d22db63ef829896d718cc3b44ae5935e3112545c9910be929de5f2846b18891ed621b87091ec91d5e2df84bb09862db237bc4bb0ead075e25d81d68b6f16dc2dc80aa85531bdc53b86f705522b9237bc6f7058a1ed454545558aaa05525b3c261029a0aea5b2d03705312d162fc8ff6942704742454823968a2e042308b72903b404c32947ff8ffe02845b2886f0aae2e1c40e882314252d965c68b63968a2e0422f8b7296b3)) (q (ReplayFast.packedGroup 6 0x1486151830e88f7169446385a3193625a2135c26b0f29106e007841b0a4211ea20dc00f0de2106a358c1891bfd08b6773801083e309845b682ba82a325e4116400f9496128c3848c9502a2003c48e832682a318dc31a9069184d003e384800f1495028601c81f0801f01a4050862302a20d2429185ef001d05465ae859f02a2118c5c5453995f23d9450f44bf8c7218d4580432787e6181430186f914710b6e43b859280d30b6c258806885b72a84034421b89e6148a034c47b0de211ec25f8349014201a416982db0e3e1ac4183874d0a46149429c85ef0be217a410d83268e9b1c7c050806905a60b7c48e88808d631c7c23d84bf0692028403482d305be24743588880897f028403482df0e3e247425f46b190d2083a260c5ef0d6101a623d871f0142292c1a484c10a4a24fc034874d127e11ec525834909821c7c050891d131e2204291824b0bde13d4227822318392206440874f1525263e13089cf119e263a49fc0a108f6292c1a484a30982325438f893f12fb1ddc5be8e2709a524fe525847b0692130464a891d127e1d3c3128f690c06310249fc47b14960d2426080a1135225f449f49a988f6292c1a48c950e3e220410785230bde17a44bb821a91032c742fb888092fb0d242608261139e233c3ef897c931f128c81b897d853217a4291406980d2148a121cdf1139e3f7c121497782c60c4a49fc2611be23f7c5dc4881a1321c6a25fcca707ba12fa193c327002a3692434c52309ea2e423fdcadd0ff5090e81b824280d314e4034474d8c3a37e4118901284c7187440e418584c6061238fc00d14960d1482f80a106a613c4384844712011c2638f8a4a8dd70b7c6fc8b7d184a328c70a46c1869a0d0450e414396aa050a155c2ab14f62922050c0a109622a84050452186921302155c9710b4e287a050c0a118de0284155891d0a422fac3758bfe8a43148481d45dda23a0fca155c6c1123a003405089ef15463554155856f15a6180c19885dd1c6e28d454c45dd8df2177486346d38e121fda360c0a11d56247430386250e9e1b143fb891d0c0e18943a786d31aaa0aac2b7800d069a2d5452e88e9115606943608a351b4a12844ff81cf149203ec4d446c1943e22ac3a689710b4e019463c83f288df3fbc4fb42ab85560284544846f15450aae1558521923a181c43442ab941a028648e84a901420d240068521098232c415545218c0e028448e86250e9e1b143fb86070692128c006891d14c2291c36044c18ade148223ac6370c6a24fa155c5f7152225f456184750c4902862548a8309522d6c48e86070c4a1d3c050862310aa0d4c6d284c1095211e43698881039e313c6aa81e30af22c4c1558d7f18a913062548a1088eb167c5b140a1895224744bb8475151211d405085f70c0e18943a7898f09822d6a4bbc4a91caa24745088ac50c0e18943a786c521aa39644bb4e638c4a1d3c36290e30bbe0fca4bec6030c0e2b024bbc97d08ea02841fa897692fb25f41fa8637094626fa72cca9921aa272a49fc4a3127d3956254894b08ea2462722ca3301f622a271bc87b10d2096c5394e2d85b20c4c77290290a912d8e4b7874e9423284423a912488f711ec5b14143828615e20f7c1e303dd314626780aa85530864154836303f128d682e803d0385284651a846314212d960c4896c8e3f355400686230e3d26a635682b104be27ba4bccfdf035e2cba0f8cda5044602540f8495f96ca0aea467cfdf1351231e2d185a512f11cbe39788ce8c0318043198f6907e61d3c4678c510b46231a48ec5571aaa1052467c8cf0b4e2472340c68112bd389e30e80a505e220723d6c7ad1eb1385e82f8e1485df0bc417747578eae1ffa5c4ca3f1fad25fe5c4893b08c2253242ec8a512420194469468190ba2d5a2aac5570d0225fa0a1c4f10c3616d40a185549c2b16f42dd80aa80f700ec03d4ad595aa25422e0c18104690b8617085c097772eec2d18c589c1716d411990309bfb073c6fbc3b11eb12a664c085a7153135fe2da8d7f16aa413a492c6051249050e7208d210ade08cc0a14d7f9afe15ea6fac5a3172929c619d8a70982b168c54c4afd8b462be256ac5a3123d184e3098ab30c1e2b52309c6110c26305257acd55001a1c7e1a4857888cf119c499419b8c4a0fcc3a786370bb618e4586871f15fa066c57a4de18aae3e7c20a4b35814a029c1718b349b3f069467d44d99b3e277a048c5b5206202444d281dd09b1377e636859d18c12996532858097d330fc2e345e18ec21d2438387230a221784274844517d1369e1d985d0863f32a418f8f5889b3133c17941a19d72068432941eb83d6369c05280a90b7a136432c4d599ebe35626cfc5a7178535ee1118229012e367a5d6cc450b462eb25dccd7b0575243e4878bb89baf17546d14dcf8822107a4c2cb150b4a26124c6c98d0b4a2d325dfc5a30c792ede5db8bbe97732ee42d389d49b0717e48244ae785721ef417d4a6f9496298a1afc35f1dde164a3b4c073005d028e27f83f10146017c5c24763815241923aec52b0a52389a1c5cdc718c10e1e2ea87688703025404b85ca8147170c1f8858d0136028a10cc76304320b345378ae686fb18cc3ae40c98192360a1b5c38706d63a1c1c08e8286d70e2c1be8e92864b0c941b5841e9b8f168c5e14da5a0aa083a6d1c5f920d9367e1bb83a6961b) (ReplayFast.packedGroup 6 0x24615580910336159409e84730a8a181c312874f0eaa1b143748c9b0ab217540e18ce7017a08fc7da8737060117562b289690d7a23b22acc41b0bee1bac46a454593ca305471043f588fa3b1a155c091033604f453c86070aca280c7f38c9a8123168c0cd85650ba60cec39d83dd1c4204f4239841b0c460a7c2ac860707ea189464885450aea19ec1558731012115162d1856508e615143b5894914611566239841b12ca279c4a489e30c721772150c1cf1665066e48f813d08e6106c2d182a10ab220d447d8957033617544b042a185421cfe2d186b8854304f42d185d30676188c46b88df07ea12a415047378586354a33dc13d0c460a860b282a1191117562fb867a8ba717dc68285d50ba63fda384c5a30e7d0aae3a885f7055628b237ccee9013e26522a2c5f7140227cc2a286248dd7160c52b46bd8b4a168c4b446b98df2174c2ef887a8d3b140c43b45518ab6154227dc503176d061627d818489fb13f46c340ad815a2662322c63f0c891a2631a8bd482b710440ad46878bfa40fa2aac6371fc1023e0478ca289930b7c652447b8c3a2dba23cc5fd0fe511be05486b8856f017415b4467817a2c8a1c1c4ad0f650a6e61c8298827b119c20d8277027a12c47558467083609dc256813c84ef188c0d88415200e066e7058554827b119c20d8689027a09dc56a819b08ea11bc1f98605127107b60f681f08337106c13b8ad508ce04f43bb84b71bf22df416f8689184a132434e819b10c60fcc2fb85d70c0a1a1c450829b120509de233813d1bf21a2420d827708f211d41c18e2108f244621c1ccf50b061af42da818d04b60e0c5dd447984ee119c09e8777096e37e45be82df0d12106c61284c9033611e423d469d8dd6017c0098da488f738842fb871707e6175c302868713f20a6c45444798b4633d441d86ea84ef119c09e8689083609dc572447596fa1ddc7c18df10d3a2b240ed8e2d042d09de3bb84b716fa37e416f8c250992066c13b8b0d0bee0fcc2eb86050d0e2c1414d88b884ef33d444586ea83373e0c6f88ca3002104f634484670836066c09e8ad504ee11ec237c639120d09de56a82d912f209dc47c863508f509de56a86070c4a1d3c13b847507e909de2fb896f0e1104f62338689033611e413b818d027a11bc60a81aa88df119c344819b08f209dc0c6896c84ef1cdc2338689033611e488e85830bee18943a7827708de128c38b83f284ef11ac50c833b04ed1cde20d84670d120b644bc8cf5033611e4710841b08ce1a2416c897914c218d467a85dc88f3106c23c8a7709462c3439b8c7507e51cde20d89af175911e616c897919ea2b3c5ff8c5c83371a24233841b08f2066a23dc92507e5066e56a847b0e6e12a4492819a8e6f23a431182d9222212844bc89a90b52250447d891f12722564275873688f72b5447388f7134a181c5b0890488f3119c20d847908f61e6432786250e9e06343628ead0d7a388246acfef13e91e6623c858308f6106c254911d0335160e2d18a1e833712840cd447b88f21a24233862308360b6423d84a112f224fc67a85a90b0606343cc857511c51e6616c9111131d160e53084eb147a292464b84390b061e6461544798836119c3448a57134a31d4312874f09521b142fb88d51fde11e24d4c657099a133c5648520934b188c16c847b2222128449f85a912f22ed45678c0d185e317439b84ed18b2263e1cc89dd05a125e60f180d917bd24fe16c91111aa6269432b8b35099a2b22344c41b0d1230dc49f8e2112eb3ba4468493f91d230dc49f48c792ea238430288c692eb062c4b8493f92e223b60c5873a91c70a8c70748c7813e238a344c46708361a2415a8951083630dc52b8b1503a206244e842b58eee37e430e8df1056a273a344c41b18ea254452b8c371cc6274223dc2a3202d11e657f84591609119e20d846708f611e420a88ed0c0225d42b2893f118e1a2249fc47912ea159420d84670c0223b420a847b0c4624fc344ccb50d1125d620d847911da311422f8b70927f006c67381e320ba092c00c900709ee38943f8893f0b6e0b5c08582bc91db11e423d841b0c0218cc4768565198e2b5487748ed895223b249ec93d07e511e64ba847908f625e4710896092f3168c5e2497588f2106c631468996261a244a548c799ce070c605805b00e21bc416b87f10be20fc40828d3e88f3106c46383dd08f22eb24a4c1e320ba005400c84a3127e17c48378d3e927f02243f883c2921f168c6c448c7895211ec20d88ed2046231a476c41b179523567b286bc918f2b541ee4881867628c223dc47b14d121a680783f28e132524235892688f7106c3118deb08f51bc60f187a9057a354c2058b4288f711ec6928a1e88f7106c52b44678836119c378847b0e12243c0d88ee91c42235239dc13d1bae0fca384c47b14d10aae25182aa8de3106c631847b88ce06c44344467883611ec23386018e76318a233c6330c02119c3118deb2162331a233cc370c4637ac31984670bee022c663460194aa274223dc41b0bee11ec39790010de111ee20d860108f6243c3b587091dd229a2384c13d035625d223dc41b0c023da43a786c508f5180630087091101180630086f09103296c5688b6513a921de19d833716cd21a620d87088e9b0cec50f471f867628b2384cc3707b91bc646a89551dd223b223dc47b07b9))))) (q (q (q (ReplayFast.packedGroup 6 0x233c0f847598c3e2f04130875884ab095475a48f998be1ffa478ca431ee51f263e48b4c8c5706540c9802e85370a7430c82a4843b17a42f8829b17b1072e0e581c51c35069e05d908082db145c6d740b182da06f4058821d034d15162a2862b140a06244c448ef986a2af40d2894288b30b6422c897887b334fc2f880888543178c15083d88deb0d2400643ed894a13c439e81e306a213f455b8897047a34fc3de83171b422afa18cc3ed0dea0c62476c09501260bca471c53d1f2d0fb61f683cf0831237646e81c7038235e20a2c145028e3fe246fc7cd070240542e54833906633ea033c067195523765778d7c91ab118449c422f9cf608bc7bb48d183ba0852464c8ef11e1180607989c1002a00ac30048c7927223166408b4091530d9c2d948a188e21194491488b81523e8a214cee708510fee1fd80a51ee922061198db9042121ee5e482ba90ef1e541e14869a1ca113a431c43d089d1eb61178f0a83d707ac3d648558b5e265c785484b880a1e621e8c3d1150224546cf8b5e9077186431648359ec63e5c32847f3880a172a007c00f0fcf0d3c29247c992a209044e847bf848208120c2c1df03090c962b78f21064a1efc690479997d242123bfc913166e3c2a3b5c00d18ed1d567ef891305710e361c68e848d731ae4188474f832a0d4c42a438d870a0e34740473f89ea064c291473b8bde402c21e473782021f4238fcc9d0ac5030e06183a683033b740c04717892e134a37cc4f1009116c62d88f290a39126e203849a8de318cc31b8c308dd317ec2fe8a2c8a271c9428946bd92c6156c63541219e060482121c2430c3e2dea35ccfb1061d15962d285648d3b09044b845e18bc23d0c46845e18316063c474459b9476371c2fc859b0bc22fc419d8eec8cf7007477f80f0816b098416980b5139d193e5be84d30eed037e06f87828c470ce450a46078bf229c2302c60b09860df2300c4af06b2113a2ecc5a50bb1177613086ba8bb3063c6d145d584c216e44dd82e91039174e5e3833b17e9105e6298417171906060c08da48b73098417486ba8b3717e43a487231bc606ac52f45658c6615660c781aa8a8b140c4624539a04e2982284caaf0efd14166e7859287770eec017413d827a2dda25fd06105ed0db679c8310864b0db41924473881a103c32b44598de21e72222c02d203504f6256813c87bb39d42978e2a85d7078c0e1807300de13f402d8897156e1ef41758e150772165a193c1e319ce070c27e805b00e6225c55b876308cd0c5e0f18ae6827b04f45bb42b18b4a25c213bc1e30d761fc472f82d6827b12ac281813c8363078c71285b915cd066e3198637128904f60cd8565027a247a0cdc19b0122061c4b68091030e3054423419b943e04f609e8277033604f42d18091030e17dc66386010c662eca0cdcde5027b168c04881870e7504e61d885348123106c04887e68143028463b409f86761112048c139013e02441588317027a388425189c307b904f604881b1013e0c5c77482b1033604e44a484a302790c5e04f8a1e8337027c0cd809105620c5c71083270c720f760d883f30c0a246a193caf708be2bca18bca1908be285a158c19b013e106c5d6845f1741066e2548138827b264c30286f8827304e404f8091036204f435c8a1508d6286209ec90f027304e404f80910362066c35c859d172611645cf4139813e02440d8841b027204f413082b1186e1ae42ea88dc8563417469f86bb002a052c42d413d836204f435c819b942a116450b413d83621bac57c8bc50c9e2d6209cc09f012206c409e841b07ba3da42d287550dd204e4130819b05621cbc811896885631aec8478ce6855709c42848fec8337280c811890c827302440d88f690e9e1b1429c809f8562066c04882ab05d2098418b84a30952027c09c82bb01f2117c25183270c6e18d45fd43278b4606c42518e210bee0fcc3ad85d71e0e24dc759892e8273168c0d88e2105d209842fb8c2707e60aec2eb860502722e0449b409f8562168c04881b1062e12a42518ee91c42066c4a4809f08be232a04fc9b1137e181404f43178b4602440d8831714c218d41f9860514790c5e2d1809103621cec158819b1292128c46342b1856202440d885a31dd238840cd82ab0c7e174c198833b0d3a2324425826105d20ae40ed86bb0576425430e81b1184a34bc41281110f922f6c4af802b062e0c9c29f83a4856302442d181b10e3e174a155c09103620aac158809103621cfa158c5a307ba21a431b84a314990aae04881b1055606c42d183dd1c42174c19d892c83370ac4239819b0b4602440d885f71c42128c43183f30bae181449b890311422f3c49742b188e602440d885a3108e3884158819b0bee174c19d8505097e0fcc3ad8733124e212c2eb861d0bee136c250813907662b6c76042b181220ac4239c19b012206c453089fd08e6168c0d885f707e6175c30284a313f228cc722859a88e7168c38083f3067632820cdc5a3033602440d886b8860313dc48042b18b4638840d883dd0562128c588893c8563168c0d885d306760f74496419b812206c40cd85a30bee174c19d8473060218e41f9863d0bb2181436c84a3195a40840e78e4505610c0618081b107e618144fc447393ee18e465083f28337168c0cd863907ba21a2180c4a30e2d0aae2d183dd1102174a0cdc3dd1401) (q (ReplayFast.packedGroup 6 0x8b630e90db05d2435c83a814d045a194a3fbc27d05451eb602387a48b8f16342e34047808e071c0e08d268ea314f479b90848df308c43d6443d939609045a5438189e2165437c838108790a5e12c82970fed176627485d88c4b18a414d86308a9b3c043a890530a9a18921f6c4e9193606342ad880884ef09dc3c783ec8c9312ec32448d78b460f82440c8030f49038e020810101c642d428a8adc90e717a44ce44578c6e115a3bdd05f0ef51f2e5d787ca8e5f362c44044c18bd21302309c0691c65035606a88728c1f033c6a246038c06183a2aec55d0c251a163978a668c8b15f432246658c6619920adc15d02b5028e27b80a2811f024c04742ad886e03ec3428e29055923561d88e430d851e963d288d512951e9649c845b16fd0a8616382a086a317dc1a845b5952a2b1a21ac4ed0f490ade15b843485fb03ec17e8d6c81fb16d4810873103ba03f21f6c4b307d9175630a85d4919f3e7407a48c3935a07c2449c08d149d1dee3bd81ee8927124c5ab90dd14cd124e31986390c6a31cc58f8c6d0b72124a433c86712c11aa644586a88f731ee464d481f9c2a207a428c3491bc115be1a4856e86133b441848ff881af42bc17482611126035c2c0456f8ade3e7a394cbab1f8515462a8872910a122861198f2b041d212e34f8e1306250516768908510960512439c28101e5211e5d4851e908709844af483785720af4134885a8c1f18243078c22904f2ef470645cd813602742e647ff8b4e197a245c0fb0915063e4b288d71186063c47b4321864225544ea818914b51f2e16b82b88b6f16dc712449d893a36823d1c9ef034a23a23c7c2d912011dee27880890326065483b83c1005d1cbe39788728ee70b1c4ff472f89524462392c0f905861f8a383c69d11d11b4e0d285c48d9701c410946b18382396a045c5fd011519be33780f101ae113a2efc39f1e51062e470818b12d502460cc809113a2295c15286b081231b2c04885e10bbe25c44238c37095e268a2efc0910d961b4c2f08199049e1c1c504869d0bbd1c1e04886cb1dd11b4e4ba88e88d972e0c04846b1849e1f2435889508123093c34081990122177e1528dfe871f177c1c746c18372186c3d146b99a56071c6a043478c060d1a343ce3d1d4214bc749452d9c7e14b474a43d39d1633cc1e98e9c87230e44411466b882202aa2e2c5c51bb1196e02688228b8b34c47c68d848b3711f43e540fd8c2a421407e86528b0318743b98ff88ab31cfc5eb85731fd115360c3891c892b0a8c35c449396ae299c80e8ade84ef008413b448b9eca1b0c78386d10cc237f43564457886e1a1a21ecbab0ac509be2fd826e870f0e1c5a242b78d76078c6a987a901b213f42f682bd1cbe102c5878ec9056d10d60f18d530f52036432d840b07023b242b143d183c61be21c9c4390cd5048609087f6865b09b439286cb0a221c1c5cc4227839e37dc24541eb85a6233a0a2c393028a128425584ad0952139419681eb0b42170c278843d1e66265c22b8049044e039c34f849316e610d40d3851b07a110d629188dd0662236c4798917086a1b4a249c4e50d3e16cc28d88dd1141115e2e184f1015211bc11b884307861c7c793800c887b1f1c411439391c618a430b8f9683d712ac25481ea865b051425584ad0952139478a861902c20cb431485cb11c615b40f5c35503fd051625084ab095a12a4272886f0c2a3fe40a28ed1187e3ccc4718309087a15b41c9907504fa05842e3854909e217d45f181eb042e146c0ff4393895212ac272886f11c612841c9443d8ef61ffa1c9c6151da235640ff886f076e3b44799833106aa146c1c9843d12720e2441b443d91ba23ec4748941125210e4369439391ba24621a3c6110c122b8a122c0171fa9090e1c483971bd9080623e84d0833701a40dd4091812229620cbc0e10879024641389ed217e25ca034c9cf04c201a424980910c3e13dc2fa4091832e40cc03490510946129405a8575200e066407380911a5a320c2cd8826832f40cc0349051056a273c24a810d09260b4c13084f1187a348420f83811f521714189406985a6273c8198df103d209845d780b500d212b4258812706263ea40cb819a83ff16cc411419789e212cc13081ff1e4e065c1e1804304021d5423d841e8403080422b41ff801a1b0422b419b85a6273c0348127062640cc2568fa909663f2c25880b5020a243c13084570336187c27b85f5165a05540ff853f0f1d07fe16989cf121e07fc2a683ac8337273c169812706263ea405a85750b0101a616989cf2066243c1219037048a01a41868cf680d30b4c4e79033121e04441308baf1b42005401583011be207a43aa8393056a02d403490070aea1edc4bf819b09561cbc048895311a615644754069939e40cc169890f022200541308baf1b4200ac1808393016a35540068af50af20d1c0348a62921f3e7480c482792a627b44e943f399ca047a1a8c63d21360fca13bc4f106a212940f187670112355c55b8897138a34fc13b87bd0362368418045558c5a185c2bb45538872130c2aa41ef89e200840f1800d03de021451a454f8606209c7dc417389de15b430b855302e602a411d836f0a9d243616c89010ca643d44838d3b012a08dc189821302663b12483c90110390f2e70c83ca92071c1436282ab1d192406010897887db16e41f648cf84c2) (ReplayFast.packedGroup 6 0x3c541db842908e2189c0688c5f1c9a038c72e86770365034678a82911d7606e4068867782c633da238c29101923c5431490e50c2e2ad44bb81b888531d041dbcf1510950c660ec87a4860f09ec3d280c91e2a21bc30a8ff9210a357418383b711b909ee14886471e2a128c76b84d1195e18a413d831910aa150c3608e4d11f2111c21485b284f70a442518ed70c5203247738ec5195e134478a8f7b0c8e11c41838f0b04f63f2400486770e9633da33bc62918be146c0c98195103a218c0808ca888e303247628f151ef60c4c33b8cf686333c547bd874108e2040418c44718522128c76b80c91dce13441838f0b1f92191c4ae828d167232bc1f38319048a088c226847118be241c3b54471874e1d5a18cc0c91e2a3dec18c43e788e23cda148c29110461194026439d85ae0aea148c39d052212a42568e4d0f4a032478a83e7060e3d7c2d788dc87cf0c4c78a8db901ce36043d2439d8522128425484ad1c9a032478a84e3073a06dc6ca880f02fe2f8c1f383ac873b032478a869f01ce0c661f487a48523032425484ad01ce128472686470f4a3c546c58831073a0c3427180271b16039c2b984451b5e2054079829106310e76026864710621e9478a839c906312a472684df14ca15cc222881508e20e9a1cec4a9095a039c1ce8daf01e633da1cec4e51c9a362c07385730c5217a41ce887301ce20c469c487388a6347a407c1b901523a9a3dcc46114a1191e25586468f6b1184466474191ba1e92323c4af0c8d1ae61198db9041d191e026849f88b611845f040678c2a019a238c40d1ede15c476a442f8f4a032478a830d02c606cc46e418b812a10ba095c637144d01de2388822809b1e9402686170c5215c45b9807708e22f4203bcb7309521d02026cc131e2a191c095804d00ee061c0c581a51b5e03cc6c5874b19f5062e4f48a8f1556168c0c54077982601340958f15147a01dc5478aab0b46069e0c6818b8ab60a5203bc1a5147a032478a8647031609140db804d034e35c418686b900ee085a0c5cf15019201dc02681a7093e0c343da8a37042e062c67c47b59e2a03243238077025601340d3849f061a1ed445c8b9b0006019410b89b28f6b063467c449f809a127c51c8c09031a345224fca3d1e2a01dc0268d150f7206343978aab034a345a0d3cf6d01e61a7c01481b71b01013602685730c5217a428f8647009a02b4073812b00ee069c45d8ba1000601944dc41a781923c546c58647009a02b40738573034e07d61868026834f01342b986290bd214741a08331032a02b4095855901923c546c585eb0c8e039c4e48cf71ebe38d407a8f7b10962c640528093014e00241bb85cb101e0e0424f8d17034e28e45e68bf90f6a2c1a0d3ce2f034a443a095c04d025615cc43986288257191c78a81a70e9636bc0798cf701923c540d38daf01e6191c3a5807702563fea0d3cf15019201dc09581f5042e0c340d383ab9eda36020facf1500ee04ac0fa88cf11e507d678a80770256069c34f81d8834f3c5403b88f302571aac0db8d8b1b721cbc01480f303ea26e203bc04d0c8e3c540d3812b0d5606dc6c581b91b72005c04a820f00ed069e2b98629075617a44ce851f073a31c4840412b8c8e3c54095874b1b5e11147b8803b033a03cc0bb817911f6069c67b48fb819212bc252843f004e0f9e31385f48257013409583e711e712bc32380c901ce0fa648a8cf687cf3c5407980f50056029c1bb83e907ce0e9a095c6471e2a23ec32388f3025600f47a581d891e70324026864711e6243c48ac30d1065243e4798cf691f703cc42580151e9523ce0808d7a8f471e8c52e431999fe07046998d371a6a34e426e8cfb063238d42408d0a809b01345b9432d831a168c19d832c91b713dc29e8ec70b251f1e3dc818b146d1ee60c688da8e8311dc601439b8f8e3ca41cd46b993722ac43dc8c0c84f7444413d4647895a12c45e8846d18051696369893281931e940648a0b1e2a169425684a901ce191c3698ab108b62a8a323cd8b1b721ae22d2c7a511e62ac42308ac48acb36bc77943cd831a4232064ca0b122a312450580c908ba304a064cf151da218c450588fb122e03242b98c690c5a17a42f68a8716e6159416182cd079a2bb22b2c6470eda1b148768522879b0ae418783110182002429140c98c5a245447d8a0b0c623b4478a80c903e606641e68ad718b60c8412c85a5191a3c321e6c633079a2b048588c42879b18cc0f981990aae15946048acb129e12f40c4808b1c1a243c76b84a5176103263d28a0b1e2a2b4c48a88fb0c62155c31685ff0bd217b45058ed11232063442790530eda1b2436187230da221640648c4d138e311c3a08b13059a36440e783cc8e831fc43b38e1f0d75032647d89190c62155c0c690530d921c8c42c884f0eda118448a88fb0c5a17b45058ed1182e26d4608891d0e82032425184a5179a1c245ce491d85860b3435d8b069233282c62c4917922e247448c905711b220fa48cc91d122e3c5448c833501e6340248cc91514163b442528918923b245c31889150ae607ea48cc4d10192353a48bca0b122a3b4425184d1019211346a749158952282c5f38a0b1227116c609490f8b4e275a47dca0b14b923de2e281a50f4923ce0d285c511d316bc6dc830e91c70b1c53943859b9a0e146e548db831226ca404cc9516ed))) (q (ReplayFast.packedGroup 6 0x1c0dd804b03d2098430c8051009e065c07080de809f000400381bb009607a425380750e86079c30c805900a6020402a80590252294c7c28dc31b6a2b740e384f1009d01d600080070376012c0f482610c32129c02887950b2242bc56e8197087d012e0038261094e014c02b82bf20e60ae403a8285010e012c65b4087800e098415f8053025a000a03ac261057e014c02b8cd3024a015c6ee404f80a6015c3cf87a104061ec2019c5890b9e18f2003c00700aa015c019889d1036204c157860b10c100ce003887f113a12f443040078002014402a80570c2a001c890803300ea3fe48428c3f016e021c476804f1b59021e1788086816f163c0d0408780aa015c33e85491b5901d601980070002015402b80750cfa36b405d8bd301fd01d689086150342163c78581530e2e3e9a019c0070c2a000401981a10b1e421478581d31f4d00ce003812d016e448430a805300ae3fe48428c3f02960bcc4478cd304fa17d42c584a7097d001e000800700aa016401981331b6100ce000812d000f185402c805300ae335c2b481a1000e3fe478583b51b9226da003c05300b215a466f87e91979000625380750002001c02980590ad2045c65e4007810e01d4253800100a600cc05480a72242102c20382f9000e06b408b83e91ce2223c2c885f50c32185c0bc888d0d560644214403380ea129c000803300ae014c33e8117196d001e000867d010e01d484280071f02084a003c0530002015c66d8087210a336403a84a7000e3352019c08700ea129c000805319fa421401986190c2e0bd44468f210d5606b42148117024506b6043908500ea129c000805500a633246658007198900ce03a84a719fa12cc0194123832205e2019c087210a01d42538001078621dc0158123022e2e940bc844b006620620c8c053000e32fa0bcc0531975048e043908500ea129c000805500a633246658007198a1a8c66140078c82001c44184b910e9021e03a84a7000201540298057010e05340a98569198233f478584d0810f129c03a80010846021a087c27d1e15021e76b856905ee39c41da80290bea134c029805900ae335c0548411081a1314087888c80eb12cc0008053000601d400084a7010d043e08781b5199d021e02c8053010315a40918ccc80eb129c0008075224202040d683c9065642bc253842f113902060e18021077e00fc0bc4075878e070c0fa802105fd00ce44182c71625001e40b8865058e202a000c4a7000201d400384b100aa015c0408033105e203437687dc8067015402c863700661982040c05500ae20a440386ed0fad00ce2fc871300663a443ea40338e2a1b6438985f91d323a4440240078002015402c8007102221ac3f08e990dae12c438986611089001e000820d025a01d40f9805500b212c42ac800718be13c46258081041600346aa8573084e36341af83851b9a36dc0198db48103156400384f100aa015c7ac831f06e23b1c28e8dbb1b8236f42b9837b1045001e30a805500b2015c89182351b7d0006106812d00da01c403a81f30102001c000808700a2015402c805721b60bb425391231b7e082c10484651b6a3cbc6e185030d5636dc0de81910d2e2ba2232c051025a0834253807100da0bb403a805500b2015c67a846510d61744443446580a201c403682ed00ea12c423242ed9a7e078c13482bd05da207a232c5f900aa016402b8cf52246321c3ad8ffd1e0e2124330886c841b04b4253805500b221fc40d889d10e2112c67784bb0e221c4c39c877119ba200413087e3057e34fc161820b041a1b1c797888c8897015402c80571036227440988710dfe35b2051c0a3011110be40d805510e220044c5886088533344678852f19d50fa6821905905ed0f8e84f8660823b047433043bb8daa3a621dbc05500b21984542883c875711543c4439b809a226204dc53f166d018602f806101360274126402590f2208a009c01300490c260d28ac4860f3e4410b41f5805a0c1a012c02520be07d2183c4ff060d05e60ce8179060f07840bb42918b820ba4329427b84da1a120fac19d167906ce03083ba82ef165436e85988223005425184b10221051e2f089d081c7010c1d340d1896630b2064c1470cd5030e306844b184501360268291093e12c406880c90186010c07186270a3606740bb8179088e17d2071c0d101863c5431486171b1611340d98daf01e6038a0d9c0c3015a18a430b829107c6058e1cd882281c71e9406481f519ed030e06880c30c5221a42f4851d0e95030e06880c90c4e06cc28b80c315ba3e62061c0c90c4e06cc06885170c8e0a4478a80c30e6e038c62f827b0946113c4e08cf702c63b9418483c3083e172c5c785bf1b5106ce78a864705220344061827b09461d2c22786010be633dc18481b30b7e341a061c7371c9a02b43a58daf01e633dc7728377018506ce772875f1151038e62f83731335034606880c90522191c3d2804d1e2a06cc22785ef1382148c07183e919ee08cc186871f0f6a33e20d9c04d020203441488647075606cc056837303ff109c0ff41b38366013478a8f6d0f4a128c18380e31ade063414886470de211845628bad21dd0eae726824588ca208a0d9c2451e2a3db4148842e81c70a443dc804c81a3113478a80c90c8e0344071830d0f4a0eac1f440e39b723b6c62f8e4d1cb9034606482910c8e) (q (ReplayFast.packedGroup 6 0x23c6284197832e29f20dec52d0a5614a471841bb8652085a0dac61d05e2327c32a41ad968e10c4488816710f60b9c15d41a1a0be17320cdd0d51c463df20cbc75d07b9051630a9085028a0b2c70b80bf0f39064620a856118cd061627683f682f30d1410d41778712208a0abc43b0d4105360a6873a826704cc309414d8326061209ec9cf01b6216c0ac8e488267098403482d311850006000865c825b2684589409f867606342d1832d0bc61794288904b013d04a63688f0701f6089c35641279b161ae2092c31b066e188a091c04d053904860268a9e822f045c22d8bfc823b18ec1c7411789522f7202cc2d900b21cc415b40ff8022066c15a40e184be09e206fc5c31c3e08f41e8842c816f147c47f8578810f15d42bc851b074d01f630d861518ce18742f685eb0f4a2b7c03e829f0da616bc11986c1036e0ae4052802910ae03dc6c9407d8c2a187456f861b18ce1e940d285ff00fa0b0c14b40818b660e9c411407d8c3a1854151800b8016186c30e88e90b8a128430a861d094601f46768ade80fb185430d87a5034a01d64048c668017002c30d861d11d218544048c67016e01d4369845b095224aa03ac4a90ea5002e30d861d11d2002c56288f71891002e040861d0c3623a40058311061e187430d86150b8a01f434f80870c2a186c2f480df0af201d4103851b096e195c754861b0bd212bc258873702ee3b9469d40df8a3a1ecc1a48345095e0dcc05dc4270049021e80385751b350206005830f096e195c118825080fb319c47785b5097202da005c61b0c3a23a42e28615017616d406f800b08da24aa005c6150176037c475861d11fa0c44187861b11d2002c46985ff0102021c2e288ef01c21bec4a98439018212bc258885d00fa2294670878701f618bc325840901f224246908a2a81c31854475861d11fa10e431b85e90d862de42768bf712b5037e30d861d0c2a23a42e280bb0b6a0c44187800b0bfe020404381a513e2260c0c480e101be0664706862f0c9611cc4ed40e188aa2a9206fc61501761874188830f0c3623a400589830bfe02042e288ef087203042578a9b096222b403e806519c21e1c317864b081203e407d8d21145629d205dc311061e186c30e800b0bfe1854040845f06220c3c30d861d11d2002c2ff86150102021c3d283090b89021e30d861518ce117c624408191d202040438c67126a26d451c8aad180204f40c4846b181225b45e688510a11021e31b85c5016e17dc09e8087017624c446588e111ea11ac491854d095e1ffc48d40bb8c6e06942af897b155227a40c4846b153a0d442578a98816f2acc369893a810f1694555408197f22a9c369892e80eb403420d400b8c3a002c0ab8dfb01ea3402005c61b0492030430e800b1dca3efc3178d98801744440054011984a37e416f877716fa18746f8806904c226ec008808f0581016616c845903c62f7c6a9806d057a053470a40578ab641e202aca0f0e561cb439a876f21d5014e31987be80a30bac193404f83de061c1368257095e012e3bd8274800f078c13b8380800320241cd881b000e00043e74007800e1f940c487a4800f1f94003803384821e92003c05300ae1acc0fe400180020164003804b0066013c028878d0f221dd43c485fd09722a1421c870f0e2a3c0436c8e990efa08b425787790f02414c760818712921e5a028c04b0066001c029805100aa19b434586d11d32203411681210ff101561cd881b0096226402a80590cda1a2c3498f070dce2ca4244405180aa016402987dd00a21f6a027c0070002015402c8053009e1f743ba811d0fad013e02780330096001c03a822d010e02041dd880c80eb013c019800700ea021e4208be1076e1c2c336407580aa014c08f80810d1e400c3fc404f8066000402740518872284a025c05110fe00ce019804b00ea021c254883c810f012c040c05500b2014c08e407580aa016421c805314250146019800700aa0164029805110ea284c21c886480a3015402c866d0d163c1c677804b90e2001e00384a114a2128c02887d6800f001c03a80530241001e003889d0096226400084a10c2a020458987fd21b6435c17482610b7241d408684991126076c14885810a8e2072040c4a30096020440384551015020604087ef08aa1fd203ac4a300e9020686d848f20e901d600084a1009f1e441d58784809700cc027805500a612840258a50809f19b434586d11d32013a028c4550fb5013e23087da800f0e6c003881a80970fcc74c4007800e18cc02a8057006619b434586950da235b425288390096204c3bd8888809717e45df403380021e6a003c4a51122000431980070f36016402b866d0d221a5439c8032800f167c41c400191320e6c25684a710e212cc003800100aa016431b84b100a217f402787c30fd6012c3f740518c6e015402c87c10faa1f5c2d383e2809f000425984b10c6e013c3e288290b4e022c3d5404f8bfa12cc31b805500b2198438787131e021d843e790d50b4e1e9a025c5a7208d001e2538001000e06ec30c8261009612c4028804f0f2a01d2027c04f00b2014c040812719990206096804f809e015402c8d0f00a2001c13086190f2a12c425380010376012c03ac591087e42ba028c04f000e098430c84a70002041402a80590966014443b8d0e80a3041400a80970f9a0a3c09b404f8002) (ReplayFast.packedGroup 6 0x20244b142f79012314a17ac80918e50bce4048bc685e3202461142ef9012315a176c80915c50bae4048bf485d3202457d42e790122c7a16fc80914e90b364048a6a858f202445842b390122482152c80912550a8640488b6852312ac13fc80918590576151815c81a32024068427990122b7a12ec80913bd090e1a1821a845b09e462c421d84c217d20f8c1a515c107964eb8241169d073658a82cd159d06f62fa87f101122cb404481e3112906be310826a8323083c394821482e713e4180415184ba179a0a6c1e3010a1f620a2ceaf054104e62f7821c825f10e434c8a070eda03e4386813907b101b613084a71a7e01b408b80f90f3a3c6437186e10e1a3abc8318486824318cc25d86f70eb6175c2344105820a078c05180890b2e1b2c27b8f1e821f17f43ad40f18412070a063c2e921b618742ea8f0b1ff208b424c81ec818b03140078be5018e208c25484771889031e0638e4d18c212a457240c7895e2ed462c801f0baa295c63185fd0d12054a00fc80918c1003e062801f0522003c05c401f818a003c41186e9018e03c45f3801f00ce12ac2508bf3172a1a2408b40f19f0620245f884ab02e5031e062800f03ca2f8205cc80917e1007e5f8846317a1003e007801f0952128c13080bf018e1d54078882304c202fc06387551f061cec26880b9021e186485784af043e1464213838c821f02e426885c310461e942bc81910b623a8c41685090a19007e13080bf018e1d5405684a9003e128c07884d1017212c415282de81e3187417484b11085007e25480ad095e098405f80c7001e1d546f889cf039e03e400f802b0992128c08b80b910122f0c2868586803f273c1a48f83017e031c0ca862b019a218a007c0bf003e37c41698fdf001e0d2429185e903e1003e05f8df11fbe12a405a82d302f20dcc3a7857915e21f9c00782c70379007e7c180bf018e1cec13087a50eaa007c07882a5100503c61308619015a42bc411821f0f6e1454097401f81ca076c0bc80bf003e3f5c445837701e202b4121882281e308fc257841b185a124a072d0b3165d031e13080c6818b31740628bea818f064c0ef91071be20542062c233015a12a460c882308ba313a05fcf8304c2053461e40bd8d5201342bd4067824221bc0338c250c2a02f425480f1003a0054015851509560d7205ec0bd009a03941278ff900ce309405f87a5095a043c25584df039a21bc06380c511b9043e07284e11ff103167858b390a7e0312072c0bd009a3b441418f5f017e03943d240679da2013414e886f0c2a0514033810f1069019e0a287a5017a01341278ed1053a02fc30a8e4d00ce32ac132827f01aa006436d8832828b1e9405e804d049e3b4414e8c25017e020409788231c9a109421080c509c60762087c3990a7a043c1b340e5849e2372062c77f035e1e2a05fc86f017a066428d80bf01ca020205fc0bd10de06644e488230a36317c7938fe30952138c25683fd06fd02f60268ed1018a02f402d80be817b031405e84df210904fe42c8de318c902f606284df018a1014768804d0c2a195465c80bd084a0bb205ec0c510de3b4430a86551fca02f409f84451b5e084c2bb8e050566227c29d413f827e12ac062886f1da2185432a8fe5095a013405e84a918be272428b8fa10ff605141428cf6827f138c062c0c5017a21bc072844507ce04fc84240e598be27246b540c5810202f4021886f0a36111425584a906b902f617582ef017a031406080970126185443784ad095612a410a80e50ae639341738cab074e0cd441f82f085cf12a401586bf05e1039625580e51ad63bec17340e5904612a425585b31df20394178c0f119ed0bbe17586f9009a094a175c217095612b4254820f05d6039c7ef87ac817f185405f84df0caa421420282ed85de0a72175ce4d0732317c1aa842b05cf3934411839910de128430a85b30a7a236c29b85431e161c8415985f480030004377417389de15b4797888517ae211c3ac81731dd61682170c4a1022d0b7e0b28de685a337546d584811ba50b2e0cc824f1ade35cc4728461118d0b1e4be85c28097098402542c1894a045a15bc4a7022d054e251811681bf417c06f81531e5a172405542b5868a0d4c4c841e98c6617f483f4117822e07a2157c477104509560c482410bfa095476142978672208a148c573212d0a3e3b2872509ad083622e882283d330a42308bfc810b13fc01481e904ce0834042906e827f103c7a24005827e0e241fc800482df03040b7427998ba16ac63141dd83ba2eac1094173868a05ca13ac0610042001a12fc6a507dd01c64138e1080db01b403885dd04c22e1c69f87f1020a0fc2128cb2514a108f616988a0844f089c5f54233901231b2113cc4f08aa3062106c2671379082602d806d00e20bb40828103103d080e13b804a80fb202430a807d0d09002e005882082b717a42f6815a82bb002c882415b8d7619343b340c988f218ec1f6400b85b244440ad84a102ba057c00590f50ca619e4064400b82b6013416c8011001507b613081ec82b7013416c815b0eee002c87a415ba052056c4e7848f0c9d056e02682d90406056c329800b80161482101c2d9205212520fec685163e1d1446041bd98ce105c2138579037a1a1a013c0270f49002e186800a83eb1954208865283cf11b462241d387320b8416c82d12222)))) (q (q (ReplayFast.packedGroup 6 0x8e0d382e1000a0b7425584ad006e12a4011809d041e073c0188249011e003469083411571023e0d382e1095612b41488075046613b431b824906f6023c2c283370e72376a04ec023006e2cf425482e1000a12b42558ac9013a34ec59a808f063502760d3803700460b8400284f1001a002426783df083d023e11983c706f60ecc6b080a1002e00a40754023834e00dc59e8005095612b403a81ef05c208cc14883c709da021c0e9824906f6008c125808f041e0b0c169823d039e0c6c1a3858507661ce471d8e030ede191417c4023800a069c01b8b3d010e12ac25682d705aa008c04e8da50f7a005c2f880b6813b069c01b8b3d000a021c16a80a505ae008c189831103de077c05b85f103aa052409c82a2810f057c0ac82d70156076c41b4037800a069c25584ad0062092425480e7006e09d41bd8d510546303c6f889cf02be076c48840378062069c3428005095612b405984e5013a00dc04382a307b20db2059c4ad0952039c002815f02b23b1413582e0813b00c42728279006f069c342818704e20014255809d006e0b8204ec4ad095609240ca806107020b6c69082e11f1e2ae418a831300560a1c13e8782810f061c139825904da00dc1c080df1f1e0c4a01bc37b046601d43648739016500c60d3807d05c21a1400284ad0956243416f8034800b12ac256809d010e069c04e8031012e0b7421084a9095a039c17084ab210232cc0548fdb000a08cc1f581f309b60dec2e18d631a7a00dc6ad851b0682009c1de81c51ac20ecc159403787aa00dc3388418813b01d4002823309da0a4425484ab096e13341ee837106f612141798337076e0c7a018c4ab095a00c4043c77702ba00d2018c075000a08cc27682dd0842025c04e81a709560dec2e180310bd213cc27a82e1077a104c1b08603010e14942ab85310e561cd4059c4350635021e25584ad069a0ca423f8da5183a085c27281a916d20c346ce40318842148c357834108260ef4170400585ba108404b81a7095612b425484f10fe20dac2038035010e0e042918fdf069a0ca42728217061a19fc07685c51a9e35346a48d2b1a8e32cc0df80b3006208940024407899a10242824087834e13c41b582dd0842021a1b5c0a7012e027424d42dd80ea15e41ae8026810f021c1d641af8c5602da04cc4ad034e12ac01a824904d60024119837b078e10546b0400982b2024c04c81a7095a12ac01a824909e20e0469087af157200ac05b800906260b740d7426b834e12b425580350492044c17180610b9209ac56480ab02be023c18a82871e590b8e1bd83c71a26359c2408d6084d712ac0308d210b922b2455c80ab0f2a057c04787f7062909262e1841d070100d617084a90eee01f4328865505c6044c43e80e71a1a353c2408d4b081609aa013c1a7095612b401382e100fa00d4124865521ea194417181130836102c8228ab88493009c0d3807d0d0a0b8425684e1099e0b7c3c782490cd10b7e25b8406806b069c254807d17ae12ac25687fb0d7e17c427882df09be00d4655836b1dea146405042df834e12b4254807d0ff613c427382e10c6e1a145368bd709561ddc87a82df0142061c13686c306e215742f34027834e2f5c25584ad082e3554625827507023e3c013441b9abe35942408d10804f12a425680e7004d105e25584ad06f6170c25482e11ad208cc35f83bd1d3a10561d9831a834f12ac00f838b0f4a01d40d38684813f027c05c441182521b0a203c30f05ce2dd41a842d58156092616a8c85106d074e03e81d310420b6402c824910391016258830e87e73c1c17dc2f7150a0d420e5c01f031a1a120cbc19700ea0d740cb8349200d065e25483fd07e609cc26a8557095e0a3451f886f009a1fcc17d81cb18b22d3463182c90372065a0e5c04d0aae21bc139828d147e0bec13987a51fae06e42ad81cb18d20b245a743fd869235da1f9c3f309520d743d283490ab60fde606846118890fce5698557212d0de6026862486bb0fcc3d242f187fe2ae2177c35d05de12e4178426b84d62ae21b2c37906c90fce2b08822872f0e5c411436386c6208a1f7c47d09690f2623e843e878f11f41e343bd88fa0f22089c47d0225045623e8114822f0ef408b410b8216045a1f4c497022d0f061e0811687c7124408b43dd898e045a1ecc4cb022d0f462468116821b043408b4107820e045a1e1c60b0aa5017e02f8d1c877f01a44f543bb8ae21d42192c4f1064906c639881b08023004423a4203a0be080a11bc2370b8d060e0c185b6868b019c4c34157868a055a047c097011d0ede2fd8604876b18fc7d64277a0be09da1d5c4ef0c3e087216dc5ef05b50e9645188e7187624121b5c3a506d6208a1d3c61108ad0e6e2ad855085bf096c12c82de858f42044a4412f8b5204ba08fca6d0586098415f863d1d8603e434a811f058d0b3616682f3074e0e6c17585a30a2507f640481fc8187202406143a790121af21cdc8090ba50e664048416871f202427d438d901213621c5c80907150e2640487ba870b2024340437f90121f4a1bdc8090a190dc640489cc86cf2024512435f901243a21aec80921790d564048dde86a7202444d43519012307a1a1c80918090ce64048b56866f20245cb432d90122a6a195c809133d0c9e4048a20863f20245d1431b90122f0a187c80911810c26404894c85f3) (q (ReplayFast.packedGroup 6 0x1841f880a3009212740b9403b806a01441308d3f03c642cc030802100760054015810d009601e404b8054809700d40308051007600ac1308d3f01b600542ee81e300de2e1c1dc85970b52018418082c3009601d201dc1e3004200ec04284fd0ed100ee13081e30bba0a1c0de83f100760392028c0c3014202745218021000e00d404a81e300c2007c0288ce70ac600ec04284fd112e00bc69f81b1021a01d4274868504f20e9c05c4051814202743b182c30042001c01a809503c6007c2fc84671ee21a142f880510b2a0e2c2d48b6b05d60bb438482f28143027452180351ee61e7204ec021000e00d404a81e30f52354c15c858b013a070c3ce860f0142030414f8d1a81431e740ee8252813b078c15c826704d2354c3d4840b057a018404e80a10216040c03981b2820701e400c8ab88143078c15c82691aa61ea420582bd03063edc76481170ac502760f182b904d20af408287a8812b078c03080950be209a42cc80a1057a040c04e8105812601ac7db83c1112d040e2f8826703861e740ee825301e3024c088819c8143078c04a85f10b2a1fc45218e1f030602747bf879c813b12bc163409583c60c5c35d87bd012a29042578562806b001c1aa8367003e17e4010830f06720a3c01a409986a2118417b4035800e0d5419c82f5006a09e2003c0070d09012e19c854f05e9001e00385fd009608cc1b3809d0172026438d875b0eda1ccc17a879304de32640c3833110a601d204cc0b900960d44148845505ed012e13b804b0139001e050802100c2078c7ac8277000e41dc04c856f00960a7c31583c1095208041778427073239ca04ec2f50d0a027419c40efa1de09e2076c54511ca0c840eb818e81d70e5c69140df825a413412840d182ca37cc6f784811b6503161918736816f0aec5a2816503b20e92059c63705c10196032824f070a31ec10240af88da02e2007c5030096003a050c2330672140c17a857d08820dfc062809da06a09e2047c4f1037a28bc0f7408381060e2c1c6827f0d0a023c0f182e7013a1ecc170830f091602e204ec38d04fe023c0f182e703c2073c1c584f10d0a0d4c0a9873b2016027405040ab8c3a2a2a050c1791aaa1bd457a83010285027604181871e1e03ec187408f84fe0e341c580831c823d642dd8099011e054c25483f50b3602741098567010102767e58080813313c40c8408f871609fc278807d0d0a0ce41c68187011e0b9c0de890104ae0b0c331408f87160e340ca818700fa09fc7ac83b109e21a141a98083054e023c1f183d1078217d432a899111da08bc2b1408f9d5a1b0c78382a700fa023c25b8655058607f2047cfd9091203ec150408788da0bda041c4ad09621eca02fc2b3064e0ba40e581d0806312cc3d28021071a00c415b8637006e09e40458684806300841df8339006e00c4342405d88162ae202acab9049900c613082b70c6e00c412a87a48063169c018403780420972013c4e90bfa18dc3ad827902560d42010c021003e009c01b805521b6435c07c8107039e12cc2589075096e167402e4055804e015416c82c3006e008400f83390c6a17e42ce876480ab009c0ae805480bb020c6d3833680ab12cc02a80370d0a008415b801f039e13ac2ce86350bf2197c7fe83b3065a0e4c18f40558042007c01b84eb0b3a009c15e82b901f2041c2f680550906195432984b70b52269c04184b1066d015601384ad057217b42f982bd020e040c0108055053e2cbc7ba8fc71a35015605482310616196201bc027004207cc08c82330e6203c42dc81e30412401c09385751fe6016414f85c51c96338c11081711a85009e2568026806b07a43424027856e0bd43198021003e17e401384b3006a078c69f82bd0be20b0c3b382f7071616a432440358042007c11984eb09660e3c01382f50bf20bdc18d83b3006a09e41308395057d00d618d83b30042007c27585f9006e179412b853505761c4c16187711835009e17b82f50042007c2fc80270d0a00d411984eb096608cc13c8259006f0c6c1d983c306a100d634282f501f218cc01084b3071600dc6a985a9006900de01084b307160bd407c801f0bf20b0c09040278042007c018802705ea18cc2fc90ca804f00c407c82f519de009c1d8823300d2041201acb49021d009e1d98cef20ce0d0a010c2b7004208cc018868501a212b4013403189660c6a013c3b30c6a2cc417d40239e0e3abc27b82f706a20bec1d885930a0e16a434c82f480370bdc3988e25025e0bd2006c6370bf20ecc75e82fa80133edc3de8114800b069c25684ab05ba00141708023001a159c00d905f09e2137c0ee88250012016413a401b800a008c16e84250062009c00d81a7001a064c0ca8b17095a12ac2b3803705c212a426f803504920dec07382e3015e342201bc08704d200da018c005034e0b8425583c7095a008c0068567032a0b74212851b074212a427184df006200dc2f6860f065e017487a81a105c500de5d787cb073a081c72440318046137c25482e1000a12b40738098801b0b740118425034e0b8400284ab095a2cf425484e309be0034119829101de0dec01885250e7e148c2ab85f10bd20dc401b80a1013100de03a82d7073a0c4407c81eb030a0cb4159805505e500c60068b3d069a0e8c1a083291b4a2f5c10b8c7708fe017c564810910bd00366aa83a30019) (ReplayFast.packedGroup 6 0x3fe41228005009a2d041578b1314a2072460340078f4a063458a4005800a001c5378153001201241c640098d0a01241a8800b0012130c17a4009887218dc2fe810f1e0e3abc00580450012387417a4009876200242d48d2104661b3c18d400d8bf218f43ad8b450db20512003c037000e0dfa004c005006e0024003804907161a14173801f0bf200dc1c48fea80130244002ca6f004e29bc25480e914de12bc00280090ade0e2c01a800d19d20e24025400994de12bc01a800d00120014119827f0d0a340c00f84eb0bfa0e2400d400d94de12bc006401b8cbe0bd41a8827908720f5a006c021001a001403086850bfa38942d484f7011229bc018894905ea0d4417b801b0cca0f041c590770c55008613f836704661a142fe875b1e0e0bd41a880350fda0c6a006c009000a29bc17a87a50d0a097413c8633011643541af86c30046054a004c0050c3e00340048132801b0084024838b006a017c00f804f001a08ca027c02100920e2c01a8ce907120014025c0230eb5008653780051a0603a2002ca6f004200dc0278005009612bc1a4873f00b2015451f87f300a213c482f8d21201600d4258886302020bc2028c03700b201540278a6f000a12bc51f87f300ea180c1bd805100b201540108a6f095e055c1ff83c7006901665378021006e013c002804b069201d402c837b00c62fb4537834900b208cc27684af04fe0d9c1b086030aae14c402e872a80c7013c01b8a6f00420014025834900b20dec2e184af00ea180c028c05102a50176856868480b30c947cf4055809e0084002804b14de0d24040405184fe0152025c0750af20d742d880490095013e53784a9009e00dc0108a6f00760d242ab8f9f06f6170c0328524809f29bc010803b095e00dc02780510b520dec37a8e41064a34847938f8902a60bc407140518076008401b80510b86013c1928a6f007612bc01b80210b861bd4793834902a6017423787f30101014601d8a6f00ea00dc301802100a212a402c86f51f16390202cca6f095e0e3402c8a6f095e0064258807e80a329bc01d84af071a00841a4803700a22bd4254821b14de018c03a405194de00ec01b802100a212a4032c075006e3c9c53784af071a018e301805982a6015611983bd05de080474d8c9306fa0ecc17940519e4e29bc1a484af1a4212a40a982ef04020bc474f8e8919e20f54028404f94de00ec0108349006e3e7c2e1837b009e149453784af1e4e01547308fa900f60f141e9831a80ab3a2c53784af00aa0f1474e805107a60f3c5a88ea080a30144537405594de12bc0548097014e19d472783a916a22cac1e98cf303ee0caa027ca6f06923e7c1bd85c31d1612bc7238e9d009e3c9c1bb84011d420f3c18d404f957629ba025c42707323a4c1b18350809312bc5374037804e29ba010ca6f0042009e257800a80430bd431990070d0a007c53787a511ae0142009c0a51e2d002e0058685006e4132005c01305ce0c6c00580ff02b9002e018800b049e097434287a5061e17f40c4820500ca3f04645400b847e002c1c2401380260b9c0108685046600dc01390db01f2432408d830e804f1a1431a803701dd004e00982e70d0a1cc403a85fd02b616e431b8037004e18f400f86cd011d004e170804905ce0adc2dc873103c6401c2ba8013053e37a43a3871e8027004c02c404985ce417c278804a806f0d4c1c5827f071a13c4024803705ce012e10180890e6241dc13383c1035d00de0248685056e054c18780370171012602580490705012e02586c3009202e421b838d04fe0e2c342830f02520b9c3c780828097012405c807d071a09fc1c58685009612b4187808f09160b9a025c2f7015e012613f838b071a1a14024804b05ce03ec202404b89e2022402783b109520fcc361404986a210e413f838b09e20e3434284b10092022446a804e80930b9c1a8843904fe0e2c342830f08221a14173825b06a209fc1c5827b030e1bd4254820d05ed00de03e82ad05c2021a008c30b03ea0802004c1f3016a00dc4e782d300d2012c30f80550012012487a8e01011a07b2004c055016a1a1400884ab00123e0c031804b1be2077c27788ff0077196c3d2401183e602d401b804b002200d4031806900aa1a141f7803b0756090c1e4403b8076072c184846d0549018e0f980b5006e01a402a804b0c3e039c3428df103b6273c07c82d304c2034c06d829307560d540318ecb19ed0156034804b016a00d405f8355003e01541194063842e018c868830e80ab12a4257800d0635012e05a804b000a1eca025cdf1009602d416981db00d2098c1bd8233039e273c07c84a905de161c028c4af0635012e05a80348093001c6f881750416077c024819d075604f43d94049830e1a140ca803b86aa0d9c3c9403585c20262004c01f0636027c3d24007804200d402882611a7e00ec0e18007019a00fc0254007806a00ec3ce81e300a242cc0e181870bba098469f9073000e007c0108049050e094c445824d093a3b7410e84f7200e1a146d7800901e2045c166838b0c6606aa024c03500761e740f1805121663dd468d403b806a01441308d3f03c641cc2ee80070042018c01d8049002a01cc035838b058e158c11f885b035a322408f4049804200d4028803b04c234fc0f190b300c2012c06d80d302e61304024404b84c234fc0f190b320e6))) (q (q (ReplayFast.packedGroup 6 0x1ac0454111809206e2046c0750119043e022810d821a0e5c020410d86ea109c0fd8105069e065c2bb81771cdd042e22980f0808711140218359095e251a065c1b7037200b4065410989860b82083c0131b8904160bb83911cd100962fd85fd0099008e1ad85150045007e012801e80cf0094597400580ce0012081c6f90009039601280e4820300940c840ff804a079207ec999000903ee1bc800481f3009415440f3823a0012078c025118d03be1f3800481db0eec00240eb804a219a074c005004a03f206fc0250d51035e06b800481bb160400240db804a0a6a06cc0250f91035601283fa81a700947e140d1804a222a067c0251189033601288de818f009446440c58f320012061c0251efd02fe42a8004817b00944c640bb804a1d8a05cc025043102de0128160816b0d1400240af804a07e2056c0250a8902ae0128f1e8153009471c40a3804a2a32050cb390009027e4e48004813b3fe40024099804a3dd204ac86f0009024e0128fd681233934002408f9e160012046c16b0009022e3188004811318640024087804a2cea042c02502cd020e0128b4c80fb00940b4407b804a059203cc02516a501d62b8800480e7009453f406f804a093a035c573000901a6316800480cb00945754063804a23c202fc02502dd017601888b480b300c4459405588da11845114053804a2d02028c45b1479013e14b8700809b00c4453404b9da20012024c83b0009011650580048083001441d8d4d1eda365a01fc02d112e077c15c403d804a282201bc0250ee62822018cbd1001e00c401b802516762f842d68aa2806f003c5518a2d004a001412c803117e600dc59d800f0d6e155c2b98be50f4a066c339818d044e198c16182c51ff22c0c06c89aa80730014012861503c6091c597403797a200c41068be0806300140338bf3001e009459d80371459003e3d2800500722f840338a2d17e618cc0078be5006212ac6fa400f800a009459d806717e628b40e48b030dd212ac007403989b6127c5e8400f804a2cec0078b95135606240294037a06a2a8a018c18d0f2500be3808a60804b0134002402395ba2c9a00fc8e314fd006e3208e568017381c0e38e50801300140268625000a002405684b1095212bc0268165001618b42f58619003600846ba80f301ea36bc0498f7f0375006e002800b0c5a18640a984a9001202b4002804d049e3b4407681991bfe001402688c70f4a001402684610879002e002801b0c4e013425884a902ca00240568e4d095e007c2248fc70016093c0118081147e0a2c18c4023800a006c31380091c9a008c06a866f014e2a5a011c005001202b4258801f0892002c02684a902ca0b2a00fc0050036013425884a902ca002472687d1003e00bc1bb401f800a006c02684b1095205942578081051a009200dc0050c4e013425884a902ca0024056855702a618dc2578331088e1134005824f033e30dc01a85f509ce0a7467b87df1ebe0a2405b4009800a12c425484af009a05940048c5f0046006c313801f088e113428a85f501aa33da00fc73706e6020200dc0050952013425881650c5a17ac30c8037089e3db46ba4009800a15540028009009a12c425481650e6e006c018801e80370014224801b096212bc02680090e6e054c2548c37084e0a742bb808107ea0dbc1f38541014e033c1308fb701be034200fc009003d00d600280d5009a00e2004c005006e002406a84b1006900e60b28cf680130014226803709620134254816519ee12bc79d84a90fbe3d7c7c982bb001100de002862d0c2e177c25484af0175006e00d8021095212bc0ff8005089210ec02684b109520594018c36f005f029c012c66f19ed007e25484af03fd006e25784471cba006c0ce8005003e18b430c8617095e3cec379844700363974017831d096236943558881017a009200fc4470962002e0028021009a32e4254800b015a0ff400f829d0536145415a85f480170014026829d000a006c0108031006e03543ef800b067e3934254804d02a608040b28cb9089a12bc19886190512060431485f5033a00bc2ab84e71dfe36942c880391b02254201cc637168a1bac56a818d05a100de0028035895201340b2844d19ed002e002804d09520594226800b19ed00c6002801b0042013465c844d02a612a4257861510de0a740c080c7033a369411a80311c0a0f7c2834031800a185411a877f0aee0cfc4c8802f015606d42c6811301ba194a013c1230009008600284a9095e113c258804d004208a40118b89060e0bfc10b4023800a02b42134021889e12c40108023004e0014056874a804f0014013862c80470014010844f0962006c011801f0c4e152c7ee4023800a113c05683af0c4e3f1a010c005004218a430b83af02c500860028021089e12c401180278c2e020408083728047008404080230a82087a011c44f003612c42f88fdc8043001425784b1089e39340118223012e0082011c0051c9a12c4227804d042e222c010c08102020dda00dc005009a006400d8e4d0696113c01f8039042e08541158fd711160ddc040401b800a12a42578019009a0084227803f0072006c10b821506de08ac7d14021895212bc2138005008600f410a8217045611340268f7501d5007e00286290c2e058a00dc04103fd002e00284af06b23cec0798619018a0a043164009800a) (ReplayFast.packedGroup 6 0x86319803d14ae28f41e58a51095a002401588aa802710cc75686c90e46143c19880210025002e3d785dd0e7a1d9c17281e30046002c2a587d9013233da013cb03096222ba011c1e301c9003e07d80230b5618cc2ab8a610f4a01e431f852700d608b42ec89d9031a213c13886e30d921c8c09f8cf5095e12cc5f588bf08da0c14007857e804716ac011402597de009423689ab00ba2c0c2ee82c300d900963208303109e1b8a011c2451831007645784ad1625002e142800a802b29840278a56802301dc12280588007000c0488005001207ea001c009000a000c02a8a5080071e940018011000a03542598023005202542ab8047030e07ec04f801517ca37d414a8be6802b0094002846d16262eb40e8401180061e94011802919ee1f7c01381d900160a1404e8089029e02547c9816d0039000e0058003050a0052001c00500f6008c050808f013a000c11b80111f2633da00ac00500f6008c67b4003801600a4001801101ba008c00280348023002c014808904ca0da414c4003811e0284002807b004600a404a808904e617c40da829900222a5c06e801502da00b433d85bd0582019c037807f1a32345c68a80b1000500b604a8005011201ac28a84f1103a062c0404025805211ea011c00901ce02d4011809f012200b43d2802512e2297452b856b007900960168023013e1e9400c884f0dc600cc05e8985004a0c12019c1d10f262c542ed80f2805b002407384b3005a415c011809f0aca04d410b8089012220fc468809319560202016c0090046027c2b2809120ae0d5c01480890a0230cc06b8b2714a608d4016821101a2040c04980c501de0202016c023013e002404880290f4a2e9c1ab90570a02035c00280950aae2c6c00c80eb0f260442011c00920ae001404a8089004600b404088d9084d00b604a808901da32aa014c00900160a0c0448095011e026c791809d0a7e08ec40e817f02f600b401483c907d21662008c00b01120a140a78010804f001406a810301a604da008c0050021009601981c913c200144e58461019d006e013800a801f0014007801b004a18cc31c845b16150096012801f00570014007805112061b8c22d80a90605006e012823f04c2006c059828e803f02cc06c823f000a295c63181c9162a098400d87650e4a1ad200dc4ab19ea339c69f86bb03c636bc0a58666802f002c013800f01ce009400b805f18fa0c1486986e30d8a1c1400d845b1819006e22d82ab1479005e005801701ce31fc013800f00360c1437186c51d1a09c425586ea8037061c18286e30d1a421c10b40178016039c013800f002e0664694845b0f8e232a00bc00b01ce036c0f9801300de00cc3d2801703320064694401781fa196a009c08708b6014a008c0110139002e0058013011601ac0cc8049002e01143d288031e4a2cfa00cc50b028d004e009810e802f002c03740138026137c0bb800b002601bc0228375002e03c47294017802601141ba8e6d02120232009c04500820e5c005808d00de0124009808b0aae01ac0cc87a5002e042400d85e11bfe03fc00c84ab186d00666f1871d1d5e006403983ed007900661208cdd1301005e005819900de1f1c0788dfe8027010402481130032005c3d2800b033201bc046804b003617847068dff0026041c07f81b913f5006e06c8acf1056020a00cc00b00de032c00c83771e4e220200cc40f081a012c05d8113001602340cc8071031e02b447282c909ba399200bc00b033201bc26e88e51c12042c6ff400b8092002c00b80190036029c06880f70f4a200c566806b1b5d006e00d8019008a02340258f7b01ea3db405285cb2011006e70980198016012c00c80630f4a17140e08d8e803301140258019003603346ba401b8032005c02580450b8602ac005808b095a01a403585ed0d76012c6808d930e96200c0634019808a006c00f800906ee00ac00c8a1a803f006c04b80a7003e01f46ba401f881a100427284ad016d006e00585c5008a364c00f8d53007e006c05780a7012e00fc0058045002e007c0258403075a020403580b904020adc2e2808500b502e625580690bda030415d40af8016011400b801f222202bc04584ab00d201ac2f682b90576076c05c882501020306254833510b502e60a08d74815f00fc0058045003e354c2e28d930096006c7bc805b92ce1e9200dc08d015e1ac40e0801a807f002c022801f0186034402d803e815f02341da8d9c80b703046ba403f909a0ae42f68068803f1714046804b1b2602bc06381a5003d005e02283970082043406f8045072e01041ba8105021a022c2bb84ad07ca146c10b400b808a046c024811d00b606dc2d78d8b0196265c79280170f5e00fc045800b022a394c0e38e0880170454046804b1b3a14e400580af017203e42d5845100d607340648ad8822b023402583b50229047606180d10d05046e02480450e5d04560638e66822329442368a2881d7368c1f084e914b9023608880eb009602343d280491b7217140f88c68822303ac08883970082037e25580de8223012c62a820d00963082075c045009631a40458115009203ac7928d8e81d7044411c8049036e05f411d8fdf00961e9407587af05721cbc792811b00d636741168a6916421a9c167411b8aee043c39f84ad072e0f940204111822204563d285c5034a012c0248ae08227)) (q (ReplayFast.packedGroup 5 0x1600180230012028a001c001000a0fdc0028003000212b445e40058012008c0fd84ad0012008c00840038012046401880010006079c0048001000a046400d80030bfa007c00b400380120464018802300ed0006000800b0966001400087a5001206342ad8df50529000600287a50ab6063442784e90bfa006c001800d08b6001c02b87190c760ccc19e844304e21b0c610860902a20002003c005079a1e92000c76d0e56001c32185310a660fe40d1800106c900362ad84e9052e04ea002c7a501f60014004806b0025001652b800d004e29a4002800e801b009c00680911489003607d800d0a06006431982b10aae03aa006c0250a0600742d4800714ba003400a89ff001228b407d8091052e00f42ab870114c240c40aa84b3039e0ec408b80211155005600480fb000e29740488a2d0aae00a400a400d801228b407d800714ba024414b803d0c66155c28186eb0e022984014800d13fd00760048a2d004a18fc31980fb0aae17e4281802b003a00b40488297005e1bac1c3402f805e12ac528402f80120152016c025005627fc01e8a5d0c121bf2015c009145a18cc07d8557005629743038a1f0956003a015c009145a18cc07d855701220a5c01780fb0122155c28181e31c4a13dc29e81010b32061c0218ee301020f6c2c140298b52001c7128a5c804b002453480fb004a01d400180bf0052155c281870114c21e8c4f78a5d00561bac6c1839b0c6e18e464785a9056e27fc1cf83a3066a28d40f180e3170900ae00189ef0c22140c01e84b3005500a6534800901f6009403a85030052013419d8a1f005a29847b38635000603ec2ab85f9007a27bc52e87490eca1cb416186df0b52023a016c0030a0600f43d189ef14ba1844015c02b047e053407089fe8057000c4f780fb0aae00f4381830513fe1b9412f8038805312cc3a68027801228b2012c009004a0a5c09284b30099009628180fb0aee155c534800301d200ba011c06b01f5008621b82fc803b00dc534400f801e2942009c0771459003e22a8a3c8017002402e4007803600ec00380fb0f4a01ac00c819900de002c61b84af001e34a46e8813101cd003e07d806b000e002c61b84af017a003c31f80610f4a00641208707004a12ac4e5400b800e03ec3d2806b003206640378557001635f46948f8d1ba1002e00c80d91bc61c9c36682710d3a00f2003c0fb0f4a196c03585a9001e002c2ab80131612001c01384550039001e03289ff000e2c5431982710d9211843918b131bc600ac2578afc802703ec3d2865b00d616a4007800b0042004c0e48082802703ec2ab860909d2063475686c30d8a1a6c371890b0025) (ReplayFast.packedGroup 0 0x803b0122244c0048be68003001400080030105))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24360 : (runProg 6 (evenMask 217) (s24360,get4 s24360 0) p24360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h44 h56 h64 h68 h76 h84 h90 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u44 (R u12 (R u4 Z555 4) 12) 44)
  have u10 := (R u44 (R u12 (R u4 Z561 4) 12) 44)
  have u16 := (R u44 (R u12 (R u4 Z564 4) 12) 44)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s24360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4359 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1100 u30 30),(R Z5339 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5797 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7515,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4664 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨Z2310,(R (R Z6131 u10 10) u28 28),Z2310,Z2310⟩,⟨Z3443,Z7800,Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z5102 u84 84),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5547,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R (R (R Z7043 u10 10) u11 11) u28 28),Z2556,Z2556⟩,Z3694⟩,⟨⟨(R u65 Z854 65),(R (R Z5219 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1823 44),(R (R Z5690 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2735,(R Z7212 u11 11),Z2735,Z2735⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4480 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5371 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2061,Z2061⟩,⟨(R Z3069 u107 107),Z7586,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4912 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5466,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6890 u10 10),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3505,Z7848,Z3505,Z3505⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z5146 u84 84),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5585 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u122 122),(R (R Z7076 u10 10) u16 16),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3778⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5267,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1850,Z1850⟩,⟨(R u62 Z2781 62),(R Z7266 u11 11),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5389 u90 90) u107 107),Z1193,Z1193⟩,⟨Z2136,(R (R Z5836 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3231,Z7630,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5054 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1499 u125 125),Z5489,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2411,Z6920,Z2411,Z2411⟩,Z3551⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1741,Z1741⟩,⟨Z2647,(R (R Z7118 u10 10) u28 28),Z2647,Z2647⟩,Z3823⟩,⟨⟨(R u4 Z976 4),(R (R Z5289 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1914,Z5749,Z1914,Z1914⟩,⟨Z2869,Z7338,Z2869,Z2869⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5860 u56 56) u120 120),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3326,Z7732,Z3326,Z3326⟩⟩,⟨⟨Z484,(R (R (R Z5079 u84 84) u90 90) u107 107),Z484,Z484⟩,⟨Z1588,(R (R Z5507 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u110 Z2484 110),(R Z6998 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3614⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,(R (R Z5660 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2676,(R Z7162 u10 10),Z2676,Z2676⟩,Z3876⟩,⟨⟨Z1056,(R (R Z5311 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1957,(R (R Z5771 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R (R Z7434 u16 16) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4384,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5802 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z7524 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4683 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,(R (R Z5451 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2319 u46 46),(R (R Z6311 u16 16) u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3449,Z7816,Z3449,Z3449⟩⟩,⟨⟨Z637,(R Z5113 u84 84),Z637,Z637⟩,⟨Z1638,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1638,Z1638⟩,⟨Z2579,(R (R Z7052 u10 10) u11 11),Z2579,Z2579⟩,Z3715⟩,⟨⟨Z875,Z5241,Z875,Z875⟩,⟨(R u44 (R u4 Z1827 4) 44),(R (R Z5699 u56 56) u120 120),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2744,(R Z7227 u11 11),Z2744,Z2744⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),(R Z5376 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,(R (R Z5820 u56 56) u120 120),Z2078,Z2078⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7599,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4943 u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z5474 u107 107),Z1461,Z1461⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6894 u10 10),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3517⟩,⟨⟨Z683,(R (R (R Z5154 u56 56) u84 84) u120 120),Z683,Z683⟩,⟨(R u65 Z1701 65),(R (R Z5595 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z7084 u10 10),Z2619,Z2619⟩,Z3784⟩,⟨⟨(R Z940 u3 3),Z5272,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1867 u68 68),(R (R Z5729 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2825,(R Z7291 u11 11),Z2825,Z2825⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1210,Z1210⟩,⟨(R u110 Z2169 110),(R (R Z5844 u56 56) u120 120),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3235 u64 64),(R Z7646 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z387,(R Z5063 u84 84),Z387,Z387⟩,⟨Z1560,Z5493,Z1560,Z1560⟩,⟨Z2430,Z6929,Z2430,Z2430⟩,Z3568⟩,⟨⟨(R u71 Z742 71),(R Z5174 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z5631,Z1752,Z1752⟩,⟨Z2656,(R (R Z7130 u10 10) u28 28),Z2656,Z2656⟩,Z3833⟩,⟨⟨(R u4 Z986 4),Z5294,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1922,(R Z5754 u107 107),Z1922,Z1922⟩,⟨(R Z2875 u120 120),Z7364,(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z4228⟩⟩,⟨⟨⟨Z270,Z4624,Z270,Z270⟩,⟨(R u121 Z1280 121),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2253 44),(R (R Z5867 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1592,Z5516,Z1592,Z1592⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R Z809 u76 76),(R Z5197 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1790 u3 3),Z5671,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2689 u56 56),(R Z7172 u10 10),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3880⟩,⟨⟨Z1067,(R (R Z5318 u90 90) u107 107),Z1067,Z1067⟩,⟨(R u110 Z1968 110),Z5781,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2955 121),(R (R Z7451 u16 16) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1125 u118 118),(R Z5356 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5807 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7530 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4711 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨(R u110 Z2326 110),(R Z6563 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3455,Z7824,Z3455,Z3455⟩⟩,⟨⟨Z647,(R (R (R Z5124 u56 56) u84 84) u120 120),Z647,Z647⟩,⟨(R (R Z1655 u94 94) u128 128),Z5565,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2585,(R Z7066 u10 10),Z2585,Z2585⟩,Z3738⟩,⟨⟨Z887,Z5258,Z887,Z887⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5712,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2764,(R Z7242 u11 11),Z2764,Z2764⟩,Z4095⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4524,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1165 71),(R Z5381 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),Z5827,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7613,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4989,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),(R (R (R Z5478 u56 56) u107 107) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z6899 u10 10),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3524⟩,⟨⟨(R u110 Z691 110),(R (R Z5158 u84 84) u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨Z2634,(R (R Z7097 u10 10) u28 28),Z2634,Z2634⟩,Z3800⟩,⟨⟨Z958,(R Z5278 u107 107),Z958,Z958⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R Z2850 u56 56),(R Z7301 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4592 u107 107),Z194,Z194⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2191 44),Z5848,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7688 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1579,Z5498,Z1579,Z1579⟩,⟨(R Z2448 u107 107),Z6968,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3589⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z5646,Z1757,Z1757⟩,⟨Z2661,(R (R Z7136 u10 10) u28 28),Z2661,Z2661⟩,Z3860⟩,⟨⟨Z1032,(R (R Z5300 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1928,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2936 57),(R Z7400 u16 16),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z4639 u56 56) u120 120),Z290,Z290⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5426,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5871,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3380,(R Z7754 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5089 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1598,Z5531,Z1598,Z1598⟩,⟨(R u121 Z2538 121),Z7035,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R Z5676 u107 107),Z1814,Z1814⟩,⟨Z2700,(R (R Z7189 u11 11) u16 16),Z2700,Z2700⟩,Z3885⟩,⟨⟨Z1075,(R Z5325 u90 90),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z7476 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5366 u90 90),Z1129,Z1129⟩,⟨Z2052,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R Z7578 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4723 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R (R Z5461 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2334,(R (R Z6886 u10 10) u16 16),Z2334,Z2334⟩,⟨Z3495,Z7831,Z3495,Z3495⟩⟩,⟨⟨Z652,(R (R (R Z5135 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨(R u1 Z1666 1),Z5580,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R (R Z7071 u10 10) u16 16),Z2596,Z2596⟩,Z3756⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5262,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1837 4),(R Z5718 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7254 u11 11) u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4543 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7621,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5023 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5483,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2402,(R Z6906 u11 11),Z2402,Z2402⟩,Z3545⟩,⟨⟨Z705,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z705,Z705⟩,⟨Z1726,Z5609,Z1726,Z1726⟩,⟨Z2643,(R Z7104 u10 10),Z2643,Z2643⟩,Z3806⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z5742,Z1900,Z1900⟩,⟨Z2864,(R Z7333 u28 28),Z2864,Z2864⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5406 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2245 44),(R (R Z5854 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3263 u125 125),(R Z7695 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5075 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1583,(R (R Z5503 u56 56) u120 120),Z1583,Z1583⟩,⟨(R Z2453 u107 107),Z6979,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3596⟩,⟨⟨Z794,(R (R (R Z5187 u56 56) u84 84) u120 120),Z794,Z794⟩,⟨Z1761,(R (R Z5651 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2668,(R Z7147 u10 10),Z2668,Z2668⟩,Z3868⟩,⟨⟨Z1049,(R (R Z5307 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1951,Z5763,Z1951,Z1951⟩,⟨(R u57 Z2941 57),(R (R Z7413 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z295,Z4652,Z295,Z295⟩,⟨(R Z1363 u28 28),Z5432,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6051,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3386,Z7782,Z3386,Z3386⟩⟩,⟨⟨Z599,(R Z5098 u84 84),Z599,Z599⟩,⟨Z1603,(R (R Z5539 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u121 Z2547 121),(R (R Z7039 u10 10) u11 11),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨(R u65 Z847 65),Z5211,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7202 u11 11),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4063⟩,⟨⟨Z1082,(R (R Z5331 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5791 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7494,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4360 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u30 30),(R Z5341 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7516,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4671,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,(R Z5445 u107 107),Z1372,Z1372⟩,⟨Z2313,(R Z6163 u10 10),Z2313,Z2313⟩,⟨Z3445,Z7801,Z3445,Z3445⟩⟩,⟨⟨Z628,(R (R Z5106 u84 84) u107 107),Z628,Z628⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5548 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,(R (R Z7044 u10 10) u11 11),Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5691,Z1824,Z1824⟩,⟨Z2740,(R Z7216 u11 11),Z2740,Z2740⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R Z5816 u107 107),Z2069,Z2069⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4915 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5470 u56 56) u120 120),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z6891 u10 10) u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3506,Z7852,Z3506,Z3506⟩⟩,⟨⟨Z679,(R (R Z5148 u84 84) u107 107),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5586,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7077 u10 10) u16 16),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3780⟩,⟨⟨Z921,(R Z5268 u107 107),Z921,Z921⟩,⟨Z1856,(R Z5723 u107 107),Z1856,Z1856⟩,⟨(R u62 Z2789 62),(R Z7272 u11 11),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,(R Z5390 u90 90),Z1203,Z1203⟩,⟨(R u44 Z2138 44),Z5838,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3232 u64 64),Z7631,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5058 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨Z2413,(R Z6922 u28 28),Z2413,Z2413⟩,Z3563⟩,⟨⟨(R u71 Z736 71),(R Z5170 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z5624 u107 107),Z1744,Z1744⟩,⟨Z2649,(R Z7122 u10 10),Z2649,Z2649⟩,Z3824⟩,⟨⟨Z977,Z5291,Z977,Z977⟩,⟨Z1919,(R (R Z5750 u56 56) u120 120),Z1919,Z1919⟩,⟨(R Z2872 u120 120),Z7347,(R Z2872 u120 120),(R Z2872 u120 120)⟩,Z4195⟩⟩,⟨⟨⟨Z247,(R (R (R Z4612 u56 56) u107 107) u120 120),Z247,Z247⟩,⟨(R u121 Z1276 121),(R Z5413 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2250 44),(R (R Z5861 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3333,(R Z7735 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1589,Z5508,Z1589,Z1589⟩,⟨(R u110 Z2495 110),(R Z6999 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3615⟩,⟨⟨(R Z806 u76 76),(R Z5192 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1773,(R Z5663 u107 107),Z1773,Z1773⟩,⟨Z2680,(R Z7166 u10 10),Z2680,Z2680⟩,Z3877⟩,⟨⟨Z1058,(R Z5313 u90 90),Z1058,Z1058⟩,⟨(R u110 Z1961 110),Z5772,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2946 57),(R Z7438 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4387 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5352 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5803 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z7525 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4684 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1376,Z5453,Z1376,Z1376⟩,⟨(R Z2320 u46 46),Z6359,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3451,Z7817,Z3451,Z3451⟩⟩,⟨⟨Z641,(R Z5114 u84 84),Z641,Z641⟩,⟨Z1640,(R Z5558 u107 107),Z1640,Z1640⟩,⟨Z2581,(R Z7055 u10 10),Z2581,Z2581⟩,Z3733⟩,⟨⟨Z877,Z5243,Z877,Z877⟩,⟨(R u44 Z1829 44),(R (R Z5702 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2757,(R (R Z7228 u11 11) u28 28),Z2757,Z2757⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4516,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R Z5378 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),Z5821,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7603,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1469 u30 30),(R Z5475 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6895 u10 10),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3519⟩,⟨⟨(R u110 Z685 110),(R Z5155 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1703 65),Z5597,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R (R Z7085 u10 10) u28 28),Z2620,Z2620⟩,Z3786⟩,⟨⟨(R Z942 u3 3),(R (R Z5274 u56 56) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5734,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2836,(R Z7293 u16 16),Z2836,Z2836⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4576,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1222,(R Z5395 u90 90),Z1222,Z1222⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨Z3254,(R Z7650 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5064 u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1563,Z5494,Z1563,Z1563⟩,⟨Z2431,Z6931,Z2431,Z2431⟩,Z3569⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R (R Z5635 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2657,(R (R Z7131 u10 10) u28 28),Z2657,Z2657⟩,Z3837⟩,⟨⟨(R u4 Z989 4),(R (R Z5295 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1923,(R Z5755 u107 107),Z1923,Z1923⟩,⟨(R Z2876 u120 120),Z7377,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4236⟩⟩,⟨⟨⟨Z285,Z4627,Z285,Z285⟩,⟨(R Z1282 u90 90),(R Z5417 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2254 44),Z5868,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3357,(R Z7749 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5086 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1594,(R (R Z5518 u56 56) u120 120),Z1594,Z1594⟩,⟨(R u57 Z2512 57),Z7019,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R Z810 u76 76),(R (R Z5199 u90 90) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1792,(R Z5672 u107 107),Z1792,Z1792⟩,⟨(R Z2691 u56 56),(R (R Z7178 u11 11) u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3881⟩,⟨⟨Z1070,(R Z5320 u90 90),Z1070,Z1070⟩,⟨Z1977,(R (R Z5783 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7455 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4411 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2024,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2024,Z2024⟩,⟨(R u57 Z3034 57),Z7533,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4712 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨(R u110 Z2328 110),Z6705,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3456,Z7825,Z3456,Z3456⟩⟩,⟨⟨Z649,(R Z5126 u84 84),Z649,Z649⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5569 u56 56) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2586,(R Z7067 u10 10),Z2586,Z2586⟩,Z3739⟩,⟨⟨Z897,(R Z5259 u107 107),Z897,Z897⟩,⟨(R u4 Z1834 4),Z5713,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7248 u11 11) u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4096⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4528,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u71 Z1167 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R (R Z5829 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7615,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5012 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z5479 u107 107),Z1484,Z1484⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6900 u10 10),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3530⟩,⟨⟨(R u110 Z693 110),(R (R Z5159 u84 84) u107 107),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1720,Z5604,Z1720,Z1720⟩,⟨Z2635,(R Z7099 u10 10),Z2635,Z2635⟩,Z3801⟩,⟨⟨(R Z964 u84 84),(R Z5279 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z5739,Z1879,Z1879⟩,⟨Z2851,(R Z7302 u16 16),Z2851,Z2851⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5401 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2194 44),(R (R Z5850 u56 56) u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7690 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5071 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1580,(R (R Z5500 u56 56) u120 120),Z1580,Z1580⟩,⟨(R Z2449 u107 107),(R Z6972 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3591⟩,⟨⟨(R u71 Z751 71),(R Z5181 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R (R Z5647 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2663,(R Z7139 u10 10),Z2663,Z2663⟩,Z3861⟩,⟨⟨Z1044,Z5301,Z1044,Z1044⟩,⟨Z1931,(R Z5759 u107 107),Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z7405 u16 16),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4252⟩⟩,⟨⟨⟨Z292,(R (R Z4640 u56 56) u120 120),Z292,Z292⟩,⟨Z1341,(R (R Z5428 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5872 u56 56) u120 120),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3382,(R Z7760 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5090 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1600,(R Z5533 u107 107),Z1600,Z1600⟩,⟨(R u121 Z2541 121),Z7036,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R u65 Z840 65),(R Z5206 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2706,(R (R Z7191 u11 11) u16 16),Z2706,Z2706⟩,Z3886⟩,⟨⟨Z1076,(R Z5326 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5787 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z7480 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4459 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),(R Z5367 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),(R Z5812 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3055 121),Z7579,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4724 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨Z2336,(R Z6887 u10 10),Z2336,Z2336⟩,⟨Z3498,Z7841,Z3498,Z3498⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R Z5139 u84 84) u107 107),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5581 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R (R (R Z7072 u10 10) u16 16) u28 28),Z2602,Z2602⟩,Z3763⟩,⟨⟨(R Z913 u84 84),Z5264,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z5719 u107 107),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R Z2771 u125 125),(R (R Z7255 u11 11) u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4544 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R (R Z5386 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5833,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z7622,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5485 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2404,(R Z6908 u11 11),Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R (R Z5163 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R (R Z5614 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2644,(R Z7105 u10 10),Z2644,Z2644⟩,Z3818⟩,⟨⟨Z969,(R Z5283 u107 107),Z969,Z969⟩,⟨Z1903,(R (R Z5744 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2865,Z7335,Z2865,Z2865⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4604 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5407 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5856,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3318,(R Z7696 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5076 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1584,Z5504,Z1584,Z1584⟩,⟨Z2454,Z6981,Z2454,Z2454⟩,Z3608⟩,⟨⟨Z798,(R Z5188 u84 84),Z798,Z798⟩,⟨Z1762,(R Z5654 u107 107),Z1762,Z1762⟩,⟨Z2670,(R Z7151 u10 10),Z2670,Z2670⟩,Z3873⟩,⟨⟨Z1051,Z5308,Z1051,Z1051⟩,⟨(R u110 Z1952 110),Z5764,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2942 57),(R Z7417 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z296,Z4660,Z296,Z296⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5434 u107 107),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6059,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3388,Z7784,Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R (R Z5099 u56 56) u84 84) u120 120),Z609,Z609⟩,⟨Z1604,Z5540,Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R (R Z7040 u10 10) u11 11),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨(R u65 Z849 65),(R Z5213 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R Z5684 u56 56) u120 120),Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7203 u11 11),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4064⟩,⟨⟨Z1088,(R Z5332 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5792 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7495,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4379,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),(R Z5346 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5800 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7520,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4672,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1373,Z5447,Z1373,Z1373⟩,⟨(R Z2316 u46 46),Z6245,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,Z7809,Z3446,Z3446⟩⟩,⟨⟨Z631,(R Z5109 u84 84),Z631,Z631⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5553 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2570,(R (R Z7047 u10 10) u11 11),Z2570,Z2570⟩,Z3708⟩,⟨⟨Z859,(R (R Z5232 u56 56) u120 120),Z859,Z859⟩,⟨(R u4 Z1825 4),Z5692,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2741,(R (R Z7217 u11 11) u28 28),Z2741,Z2741⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4502 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),(R Z5374 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z5818,Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7595 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4919 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5471,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6892 u10 10),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3510⟩,⟨⟨Z680,(R Z5150 u84 84),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7081 u10 10) u16 16),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3782⟩,⟨⟨Z926,Z5269,Z926,Z926⟩,⟨(R Z1865 u108 108),(R Z5724 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2790 62),(R Z7278 u11 11),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4567,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5391 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2161 u10 10) u46 46),(R (R Z5840 u56 56) u120 120),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R Z3233 u64 64),Z7637,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5060 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1554,(R (R Z5491 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2425,Z6923,Z2425,Z2425⟩,Z3564⟩,⟨⟨(R u71 Z739 71),(R Z5171 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5627,Z1746,Z1746⟩,⟨Z2651,(R Z7126 u10 10),Z2651,Z2651⟩,Z3825⟩,⟨⟨(R u4 Z980 4),Z5292,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1920,(R (R Z5751 u56 56) u120 120),Z1920,Z1920⟩,⟨(R Z2873 u120 120),(R Z7356 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,Z4215⟩⟩,⟨⟨⟨Z267,(R Z4619 u107 107),Z267,Z267⟩,⟨(R u121 Z1277 121),(R Z5414 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5863 u56 56) u120 120),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3341,(R Z7738 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5081 u84 84) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1590,Z5509,Z1590,Z1590⟩,⟨(R (R Z2505 u108 108) u128 128),Z7003,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3616⟩,⟨⟨(R Z807 u76 76),(R Z5193 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1787 u3 3),Z5665,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2681,(R Z7170 u10 10),Z2681,Z2681⟩,Z3878⟩,⟨⟨Z1060,(R Z5316 u90 90),Z1060,Z1060⟩,⟨Z1963,(R (R Z5776 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R (R Z7447 u16 16) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4391,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z5353 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7528 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1377,Z5454,Z1377,Z1377⟩,⟨(R u110 Z2323 110),(R Z6363 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3452,Z7821,Z3452,Z3452⟩⟩,⟨⟨Z644,(R Z5116 u84 84),Z644,Z644⟩,⟨Z1649,Z5560,Z1649,Z1649⟩,⟨Z2582,(R (R Z7058 u10 10) u28 28),Z2582,Z2582⟩,Z3735⟩,⟨⟨Z879,(R (R Z5244 u56 56) u120 120),Z879,Z879⟩,⟨(R u4 Z1831 4),(R (R Z5705 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2758,(R Z7232 u11 11),Z2758,Z2758⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4520 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),Z5822,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7604,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z334,Z4964,Z334,Z334⟩,⟨(R Z1470 u30 30),(R Z5476 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6896 u10 10),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3521⟩,⟨⟨(R u110 Z687 110),(R Z5156 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1704 65),Z5598,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z7093 u10 10),Z2623,Z2623⟩,Z3789⟩,⟨⟨(R Z943 u3 3),Z5276,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5735 u56 56) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2847 u56 56),(R Z7295 u16 16),(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z4578 u56 56) u120 120),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R Z1229 u84 84),(R Z5396 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u110 Z2180 110),Z5846,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3255,Z7654,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z418 65),(R Z5066 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,Z5495,Z1566,Z1566⟩,⟨Z2435,(R Z6940 u16 16),Z2435,Z2435⟩,Z3570⟩,⟨⟨(R u71 Z746 71),(R Z5176 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R (R Z5640 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2658,(R (R Z7132 u10 10) u28 28),Z2658,Z2658⟩,Z3854⟩,⟨⟨(R Z992 u28 28),Z5297,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1924,(R Z5756 u107 107),Z1924,Z1924⟩,⟨Z2877,Z7383,Z2877,Z2877⟩,Z4240⟩⟩,⟨⟨⟨Z287,Z4635,Z287,Z287⟩,⟨(R (R Z1310 u28 28) u30 30),Z5419,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5869 u56 56) u120 120),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5087 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1595,Z5527,Z1595,Z1595⟩,⟨(R u57 Z2518 57),Z7022,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5201 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5673 u107 107),Z1794,Z1794⟩,⟨Z2694,(R Z7182 u11 11),Z2694,Z2694⟩,Z3882⟩,⟨⟨Z1072,(R Z5321 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5784,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7469 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4412 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5363 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2030,(R Z5809 u107 107),Z2030,Z2030⟩,⟨(R u121 Z3045 121),Z7539,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4720,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨(R u110 Z2330 110),(R (R Z6884 u10 10) u11 11),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3458,Z7826,Z3458,Z3458⟩⟩,⟨⟨Z650,(R Z5127 u84 84),Z650,Z650⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5574 u56 56) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2589,(R (R Z7068 u10 10) u16 16),Z2589,Z2589⟩,Z3741⟩,⟨⟨Z909,Z5260,Z909,Z909⟩,⟨(R u44 Z1835 44),(R (R Z5714 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7251 u11 11) u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4100⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4532,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u71 Z1169 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z5830,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7618,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5018 u56 56) u120 120),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1487,(R Z5480 u107 107),Z1487,Z1487⟩,⟨(R u110 Z2396 110),(R Z6903 u11 11),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3531⟩,⟨⟨(R u110 Z696 110),(R (R Z5160 u84 84) u107 107),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1723,Z5607,Z1723,Z1723⟩,⟨Z2640,(R Z7101 u10 10),Z2640,Z2640⟩,Z3803⟩,⟨⟨(R Z966 u84 84),(R Z5280 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R (R Z5740 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2862,Z7314,Z2862,Z2862⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5402 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2243 44),(R (R Z5851 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7691 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5072 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1581,Z5501,Z1581,Z1581⟩,⟨(R Z2450 u107 107),Z6973,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3593⟩,⟨⟨Z754,(R Z5182 u84 84),Z754,Z754⟩,⟨Z1759,Z5649,Z1759,Z1759⟩,⟨Z2665,(R Z7145 u10 10),Z2665,Z2665⟩,Z3864⟩,⟨⟨Z1046,Z5302,Z1046,Z1046⟩,⟨Z1937,(R Z5760 u107 107),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7408 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z293,Z4647,Z293,Z293⟩,⟨Z1352,Z5429,Z1352,Z1352⟩,⟨(R u44 Z2259 44),(R Z6029 u10 10),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3384,Z7780,Z3384,Z3384⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5093 u84 84) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1601,Z5534,Z1601,Z1601⟩,⟨(R u121 Z2542 121),(R (R Z7037 u10 10) u11 11),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R Z5207 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R Z5678 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z7192 u11 11) u16 16) u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4059 u90 90)⟩,⟨⟨Z1077,(R Z5329 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7490,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R Z5369 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z5813 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),Z7581,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4727 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5464 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R Z6888 u10 10),Z2339,Z2339⟩,⟨Z3500,Z7842,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5142 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5583,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7074 u10 10) u16 16),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3775⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,(R Z5720 u107 107),Z1845,Z1845⟩,⟨(R u62 Z2777 62),(R (R Z7256 u11 11) u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4555 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5834,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7625,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5044 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5486,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2407,(R Z6911 u11 11),Z2407,Z2407⟩,Z3547⟩,⟨⟨(R u7 Z720 7),(R (R Z5164 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R Z5617 u107 107),Z1732,Z1732⟩,⟨Z2645,(R Z7106 u10 10),Z2645,Z2645⟩,Z3821⟩,⟨⟨Z971,(R Z5284 u107 107),Z971,Z971⟩,⟨Z1905,(R (R Z5747 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2866,Z7336,Z2866,Z2866⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4608 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2247 44),(R (R Z5857 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3319,Z7699,Z3319,Z3319⟩⟩,⟨⟨Z436,(R (R Z5077 u84 84) u90 90),Z436,Z436⟩,⟨Z1585,Z5505,Z1585,Z1585⟩,⟨(R u44 Z2459 44),(R Z6993 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3610⟩,⟨⟨Z800,(R Z5189 u84 84),Z800,Z800⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨Z2674,(R Z7158 u10 10),Z2674,Z2674⟩,Z3874⟩,⟨⟨Z1053,Z5309,Z1053,Z1053⟩,⟨Z1954,(R (R Z5765 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2943 57),(R (R Z7424 u16 16) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z297,(R (R Z4662 u56 56) u120 120),Z297,Z297⟩,⟨Z1368,Z5438,Z1368,Z1368⟩,⟨Z2295,(R (R Z6111 u10 10) u16 16),Z2295,Z2295⟩,⟨Z3390,Z7796,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z5100 u84 84),Z620,Z620⟩,⟨Z1605,Z5543,Z1605,Z1605⟩,⟨(R u121 Z2550 121),(R (R Z7041 u10 10) u11 11),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩,⟨⟨(R u65 Z851 65),Z5215,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1820 44),Z5686,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2719,(R Z7204 u11 11),Z2719,Z2719⟩,Z4067⟩,⟨⟨(R Z1097 u30 30),(R Z5336 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7499,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4383,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z5348 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5801 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R Z7522 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4679,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R Z2318 u46 46),Z6271,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3447,Z7810,Z3447,Z3447⟩⟩,⟨⟨Z635,(R (R (R Z5112 u56 56) u84 84) u120 120),Z635,Z635⟩,⟨Z1637,(R Z5554 u107 107),Z1637,Z1637⟩,⟨Z2576,(R (R Z7050 u10 10) u11 11),Z2576,Z2576⟩,Z3713⟩,⟨⟨Z864,Z5240,Z864,Z864⟩,⟨(R u44 Z1826 44),(R (R Z5695 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2743,(R Z7221 u11 11),Z2743,Z2743⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4504 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1148 7),(R Z5375 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),Z5819,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3106,Z7598,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z331 71),(R Z4942 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5473 u107 107),Z1447,Z1447⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6893 u10 10),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3512⟩,⟨⟨(R u110 Z682 110),(R Z5153 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u65 Z1700 65),(R Z5589 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7082 u10 10),Z2613,Z2613⟩,Z3783⟩,⟨⟨(R Z938 u3 3),Z5270,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5728,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u62 Z2792 62),(R Z7280 u11 11),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5393 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u110 Z2167 110),Z5843,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3234 u64 64),(R Z7643 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z386 u68 68),(R Z5062 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1557,Z5492,Z1557,Z1557⟩,⟨Z2429,Z6926,Z2429,Z2429⟩,Z3566⟩,⟨⟨(R u71 Z740 71),(R Z5172 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R (R Z5629 u56 56) u120 120),Z1750,Z1750⟩,⟨Z2652,(R (R Z7128 u10 10) u28 28),Z2652,Z2652⟩,Z3830⟩,⟨⟨(R u4 Z982 4),Z5293,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1921,Z5752,Z1921,Z1921⟩,⟨(R Z2874 u120 120),(R Z7359 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨Z268,(R Z4620 u107 107),Z268,Z268⟩,⟨(R u121 Z1279 121),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z5866 u56 56) u120 120),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3351,(R Z7740 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1591,(R Z5512 u107 107),Z1591,Z1591⟩,⟨Z2507,Z7011,Z2507,Z2507⟩,Z3618⟩,⟨⟨Z808,(R Z5195 u90 90),Z808,Z808⟩,⟨(R Z1788 u3 3),(R (R Z5669 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2686,(R Z7171 u10 10),Z2686,Z2686⟩,Z3879⟩,⟨⟨Z1064,(R Z5317 u90 90),Z1064,Z1064⟩,⟨(R u110 Z1965 110),(R (R Z5780 u56 56) u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2948 57),(R (R Z7450 u16 16) u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4396,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5354 u90 90) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),(R Z5806 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7529 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4700 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R Z5455 u107 107),Z1388,Z1388⟩,⟨(R u110 Z2325 110),Z6419,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3454,Z7822,Z3454,Z3454⟩⟩,⟨⟨Z646,(R Z5121 u84 84),Z646,Z646⟩,⟨(R (R Z1654 u94 94) u128 128),Z5562,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2584,(R Z7062 u10 10),Z2584,Z2584⟩,Z3737⟩,⟨⟨Z882,(R (R Z5255 u56 56) u120 120),Z882,Z882⟩,⟨(R u44 Z1832 44),(R (R Z5706 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2761,(R (R Z7238 u11 11) u28 28),Z2761,Z2761⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4523,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),(R Z5380 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),(R (R Z5825 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7612,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4976 u56 56) u120 120),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1471 u30 30),(R Z5477 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6898 u10 10),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3522⟩,⟨⟨Z689,(R (R Z5157 u84 84) u107 107),Z689,Z689⟩,⟨Z1706,(R Z5599 u107 107),Z1706,Z1706⟩,⟨Z2632,(R Z7096 u10 10),Z2632,Z2632⟩,Z3799⟩,⟨⟨Z954,(R Z5277 u107 107),Z954,Z954⟩,⟨(R (R Z1870 u68 68) u108 108),Z5736,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2848 u56 56),(R (R Z7297 u16 16) u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4580 u56 56) u120 120),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5397 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5847 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3257,Z7687,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R Z5067 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1574,(R (R Z5496 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2437,Z6965,Z2437,Z2437⟩,Z3572⟩,⟨⟨(R u71 Z748 71),(R Z5178 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R (R Z5644 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2660,(R (R Z7134 u10 10) u28 28),Z2660,Z2660⟩,Z3859⟩,⟨⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z1925,(R Z5757 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2935 57),(R Z7398 u16 16),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z289,Z4636,Z289,Z289⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5422 u107 107),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u44 Z2256 44),(R (R Z5870 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3378,(R Z7752 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z540 u76 76),(R Z5088 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1597,(R (R Z5529 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u121 Z2535 121),Z7026,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R Z5204 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),(R Z5675 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2695,(R (R Z7188 u11 11) u16 16),Z2695,Z2695⟩,Z3884⟩,⟨⟨Z1073,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z5785,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7474 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4435 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5364 u90 90) u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2041,(R Z5810 u107 107),Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7572,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4722 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z5460,Z1392,Z1392⟩,⟨Z2332,(R Z6885 u10 10),Z2332,Z2332⟩,⟨Z3491,Z7830,Z3491,Z3491⟩⟩,⟨⟨Z651,(R Z5128 u84 84),Z651,Z651⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨Z2590,(R (R Z7069 u10 10) u16 16),Z2590,Z2590⟩,Z3754⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5261,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5715,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7252 u11 11) u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4107⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z5831,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7620,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z5019,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1490,Z5482,Z1490,Z1490⟩,⟨Z2401,(R Z6905 u11 11),Z2401,Z2401⟩,Z3534⟩,⟨⟨(R Z699 u94 94),(R (R Z5161 u84 84) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1724,(R Z5608 u107 107),Z1724,Z1724⟩,⟨Z2642,(R Z7102 u10 10),Z2642,Z2642⟩,Z3805⟩,⟨⟨(R Z967 u84 84),(R Z5281 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨Z2863,Z7326,Z2863,Z2863⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1235,Z1235⟩,⟨(R u44 Z2244 44),Z5852,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7694 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5073 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1582,Z5502,Z1582,Z1582⟩,⟨(R Z2452 u107 107),Z6976,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3595⟩,⟨⟨Z787,(R (R (R Z5184 u56 56) u84 84) u120 120),Z787,Z787⟩,⟨Z1760,(R (R Z5650 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2666,(R Z7146 u10 10),Z2666,Z2666⟩,Z3866⟩,⟨⟨Z1047,(R (R Z5304 u56 56) u120 120),Z1047,Z1047⟩,⟨(R Z1949 u46 46),Z5762,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2940 57),(R Z7412 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z294,Z4648,Z294,Z294⟩,⟨Z1359,Z5431,Z1359,Z1359⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6031 u10 10),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3385,Z7781,Z3385,Z3385⟩⟩,⟨⟨(R Z545 u107 107),(R Z5096 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1602,Z5535,Z1602,Z1602⟩,⟨(R u121 Z2544 121),(R (R (R Z7038 u10 10) u11 11) u16 16),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3666⟩,⟨⟨(R u65 Z845 65),Z5210,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R Z5679 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7196 u11 11) u16 16),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4060 u90 90)⟩,⟨⟨Z1079,(R Z5330 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5790 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2057,Z2057⟩,⟨(R u121 Z3059 121),Z7582,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4728 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5465,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6889 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z7847,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7075 u10 10) u16 16),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3776⟩,⟨⟨(R Z915 u90 90),Z5266,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,(R Z5721 u107 107),Z1847,Z1847⟩,⟨(R u62 Z2780 62),(R Z7259 u11 11),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4556 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R (R Z5388 u90 90) u107 107),Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R (R Z5835 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3211,Z7626,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5051 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5487,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2408,(R Z6916 u11 11),Z2408,Z2408⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R Z5168 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5621 u107 107),Z1740,Z1740⟩,⟨Z2646,(R Z7112 u10 10),Z2646,Z2646⟩,Z3822⟩,⟨⟨(R u4 Z973 4),Z5285,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1909,Z5748,Z1909,Z1909⟩,⟨Z2868,Z7337,Z2868,Z2868⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5410 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2248 44),Z5859,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3321,Z7705,Z3321,Z3321⟩⟩,⟨⟨Z473,(R (R Z5078 u84 84) u90 90),Z473,Z473⟩,⟨Z1586,(R (R Z5506 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u110 Z2482 110),(R Z6995 u28 28),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3613⟩,⟨⟨Z804,(R (R (R Z5190 u56 56) u84 84) u120 120),Z804,Z804⟩,⟨Z1764,Z5658,Z1764,Z1764⟩,⟨Z2675,(R Z7161 u10 10),Z2675,Z2675⟩,Z3875⟩,⟨⟨Z1054,(R (R Z5310 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u110 Z1955 110),Z5767,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2944 57),(R Z7428 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨Z298,(R (R Z4663 u56 56) u120 120),Z298,Z298⟩,⟨Z1369,(R (R Z5440 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2306,(R Z6127 u10 10),Z2306,Z2306⟩,⟨Z3441,Z7798,Z3441,Z3441⟩⟩,⟨⟨Z621,(R Z5101 u84 84),Z621,Z621⟩,⟨Z1606,Z5545,Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R (R Z7042 u10 10) u11 11),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩,⟨⟨(R u65 Z853 65),Z5216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1822 4),Z5688,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2731,(R (R Z7205 u11 11) u28 28),Z2731,Z2731⟩,Z4068⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),(R Z5795 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩,Z4344⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24360 ok24360)
