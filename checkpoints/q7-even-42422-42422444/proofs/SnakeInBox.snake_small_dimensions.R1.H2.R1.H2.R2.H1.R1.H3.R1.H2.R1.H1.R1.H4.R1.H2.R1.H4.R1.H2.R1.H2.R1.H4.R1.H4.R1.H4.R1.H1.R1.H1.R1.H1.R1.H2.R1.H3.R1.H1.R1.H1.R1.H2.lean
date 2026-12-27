import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s9788 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1957999) (lf 6711509036) (lf 77978150488493595035746308)) (node (lf 88520954929301) (lf 3424565) (lf 891794097059708948) (lf 88520954929301)) (node (lf 136352328261784) (lf 136348770959404) (lf 136352328261784) (lf 136352328261784)) (node (lf 1794259) (lf 15033172044) (lf 1794259) (lf 1794259))) (node (node (lf 13221601413) (lf 2023635) (lf 139646433263668) (lf 13221601413)) (node (lf 12013854883) (lf 3514795) (lf 7453250307880231714852) (lf 12013854883)) (node (lf 175926223028272) (lf 10200989720) (lf 175926223028272) (lf 175926223028272)) (node (lf 66526963769417) (lf 139654620758136) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 42334217707533) (lf 2023655) (lf 1035944469373681748) (lf 42334217707533)) (node (lf 57727112241161) (lf 3539321) (lf 57727112241161) (lf 57727112241161)) (node (lf 954873085387358340) (lf 15435874344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101321435) (lf 136347495333928) (lf 15101321435) (lf 15101321435))) (node (node (lf 1543675923) (lf 140204243271902) (lf 891813890416492552) (lf 1543675923)) (node (lf 35737416605737) (lf 1138740) (lf 35737416605737) (lf 35737416605737)) (node (lf 13490487432) (lf 868404) (lf 13490487432) (lf 13490487432)) (node (lf 13134604255219359170596) (lf 1117015860944044072) (lf 13134604255219359170596) (lf 13134604255219359170596)))) (node (node (node (lf 1204359) (lf 17114718383) (lf 1144037459110920236) (lf 1204359)) (node (lf 981871590588432522) (lf 3408183) (lf 6272631660065350516762) (lf 981871590588432522)) (node (lf 104466155454634) (lf 9328754742) (lf 104466155454634) (lf 104466155454634)) (node (lf 51133264076821) (lf 14227898452) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 1237127) (lf 135255098540210) (lf 109957874253878) (lf 1237127)) (node (lf 55528357437477) (lf 3539301) (lf 12348751952) (lf 55528357437477)) (node (lf 106115691389089) (lf 83566373699608) (lf 106115691389089) (lf 106115691389089)) (node (lf 51133398278171) (lf 123151745122344) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 81605370723245044590002182) (lf 1693419988264583272) (lf 1117019159478976612) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 3391869) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852103) (lf 819244) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114587355) (lf 1035930175722176552) (lf 17114587355) (lf 17114587355))) (node (node (lf 12013756563) (lf 3195139) (lf 7305793433487435923464) (lf 12013756563)) (node (lf 3691421747) (lf 13422878792) (lf 3691421747) (lf 3691421747)) (node (lf 113263322349706) (lf 14227767350) (lf 113263322349706) (lf 113263322349706)) (node (lf 1108012517094375590) (lf 139646433263656) (lf 1108012517094375590) (lf 1108012517094375590)))) (node (node (node (lf 7158066364012550996100) (lf 1007735) (lf 139646432886836) (lf 7158066364012550996100)) (node (lf 14966595743) (lf 3391803) (lf 7010528444612839030810) (lf 14966595743)) (node (lf 69823350956087) (lf 136348502523980) (lf 69823350956087) (lf 69823350956087)) (node (lf 14295908500) (lf 15033204832) (lf 14295908500) (lf 14295908500))) (node (node (lf 684626317392527492) (lf 958517) (lf 123152013983798) (lf 684626317392527492)) (node (lf 1351842) (lf 3285391) (lf 108858631192646) (lf 1351842)) (node (lf 106115624272032) (lf 360488) (lf 106115624272032) (lf 106115624272032)) (node (lf 120410617757850) (lf 3624304680) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1302663) (lf 2039992) (lf 7305541231908302716936) (lf 1302663)) (node (lf 7449468971) (lf 3506557) (lf 7449468971) (lf 7449468971)) (node (lf 48933166964745) (lf 442420) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101313184) (lf 1035933474257109032) (lf 15101313184) (lf 15101313184))) (node (node (lf 83572884127876) (lf 3547567) (lf 74772696924168) (lf 83572884127876)) (node (lf 1387172460461703188) (lf 15033524320) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966972615) (lf 16643981366) (lf 14966972615) (lf 14966972615)) (node (lf 66527500755017) (lf 3624304684) (lf 66527500755017) (lf 66527500755017)))) (node (node (node (lf 4630814725) (lf 1007667) (lf 6711509044) (lf 4630814725)) (node (lf 123708011454623) (lf 3490125) (lf 6272640672762163413028) (lf 123708011454623)) (node (lf 140200686117023) (lf 1035951068658057312) (lf 140200686117023) (lf 140200686117023)) (node (lf 135254024700054) (lf 16643981412) (lf 135254024700054) (lf 135254024700054))) (node (node (lf 1155211) (lf 8523800631) (lf 1035930175722520634) (lf 1155211)) (node (lf 126455045701766) (lf 3375481) (lf 126455045701766) (lf 126455045701766)) (node (lf 1613893) (lf 622632) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 116553870114856) (lf 6510321749) (lf 6510321749))) (node (node (lf 10805715081) (lf 1007675) (lf 7305586267904576503816) (lf 10805715081)) (node (lf 16040452267) (lf 3539327) (lf 16040452267) (lf 16040452267)) (node (lf 57729796874249) (lf 14227767348) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181475939) (lf 116554944118824) (lf 7181475939) (lf 7181475939))) (node (node (lf 10268893331) (lf 3162391) (lf 6272586616372495335436) (lf 10268893331)) (node (lf 11437512784544503578646) (lf 16644137080) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107603027) (lf 13422592072) (lf 6107603027) (lf 6107603027)) (node (lf 66527500509225) (lf 136347495333932) (lf 66527500509225) (lf 66527500509225))))) (node (node (node (node (lf 1106053) (lf 17114718439) (lf 136347495530540) (lf 1106053)) (node (lf 101715094462613) (lf 3473717) (lf 81370840432660) (lf 101715094462613)) (node (lf 34638576050203) (lf 123154362794036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1744981) (lf 819276) (lf 1744981) (lf 1744981))) (node (node (lf 188423) (lf 2023603) (lf 102261292744758) (lf 188423)) (node (lf 15235080355) (lf 3391845) (lf 7010555471708161441828) (lf 15235080355)) (node (lf 175926223028256) (lf 10201169944) (lf 175926223028256) (lf 175926223028256)) (node (lf 66526963769369) (lf 3624239144) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 42334217674757) (lf 2039929) (lf 119853881786458) (lf 42334217674757)) (node (lf 57727112224777) (lf 3187075) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486189767) (lf 868392) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025195727) (lf 139646432870440) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 5570207763) (lf 140204243271870) (lf 101164197216264) (lf 5570207763)) (node (lf 12953460911) (lf 1138742) (lf 12953460911) (lf 12953460911)) (node (lf 58829174317131) (lf 16643981364) (lf 58829174317131) (lf 58829174317131)) (node (lf 13134604253569890156580) (lf 126450683117608) (lf 13134604253569890156580) (lf 13134604253569890156580)))) (node (node (node (lf 1597575) (lf 140203773452495) (lf 136347495727148) (lf 1597575)) (node (lf 2214846487) (lf 3424567) (lf 6493992588950267789338) (lf 2214846487)) (node (lf 104466155389082) (lf 123154362794038) (lf 104466155389082) (lf 104466155389082)) (node (lf 48933972254741) (lf 14227947604) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1368199) (lf 991349) (lf 1144024264971190326) (lf 1368199)) (node (lf 55528894308389) (lf 3359083) (lf 12348883032) (lf 55528894308389)) (node (lf 106115691323553) (lf 83569594925080) (lf 106115691323553) (lf 106115691323553)) (node (lf 104576584825608357357961290) (lf 126450682658856) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1187975) (lf 1693419988264583256) (lf 1144040757645852772) (lf 1187975)) (node (lf 24741897609229) (lf 3416479) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 868396) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587343) (lf 102261695397928) (lf 17114587343) (lf 17114587343))) (node (node (lf 1220629) (lf 3260675) (lf 891787498379329544) (lf 1220629)) (node (lf 3959857203) (lf 1138764) (lf 3959857203) (lf 3959857203)) (node (lf 44535388921869) (lf 15033172022) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 126450951569448) (lf 1108016365720617126) (lf 1108016365720617126)))) (node (node (node (lf 1409392645) (lf 974947) (lf 102261292744756) (lf 1409392645)) (node (lf 14966579351) (lf 3408193) (lf 7453250302382673575962) (lf 14966579351)) (node (lf 69823216705591) (lf 1008922873824018516) (lf 69823216705591) (lf 69823216705591)) (node (lf 117112082825364) (lf 136354475212896) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 1138699) (lf 8523817079) (lf 1035951066443415606) (lf 1138699)) (node (lf 1351812) (lf 3482023) (lf 6980042832) (lf 1351812)) (node (lf 106115624206496) (lf 426024) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510321755) (lf 102258474123304) (lf 6510321755) (lf 6510321755))) (node (node (lf 1433759) (lf 1040507) (lf 7305577260705321746440) (lf 1433759)) (node (lf 11879702695) (lf 3539325) (lf 11879702695) (lf 11879702695)) (node (lf 57729259986953) (lf 12885426228) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101313184) (lf 6711509032) (lf 15101313184) (lf 15101313184))) (node (node (lf 116558232961156) (lf 3211535) (lf 74773770665992) (lf 116558232961156)) (node (lf 1387172460461588500) (lf 1138788) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16040845519) (lf 12885524544) (lf 16040845519) (lf 16040845519)) (node (lf 66527500754985) (lf 102258474123308) (lf 66527500754985) (lf 66527500754985)))) (node (node (node (lf 9463472261) (lf 811059) (lf 136347495530548) (lf 9463472261)) (node (lf 106113677861009) (lf 3277139) (lf 828753601907441700) (lf 106113677861009)) (node (lf 140200551866543) (lf 1117015861950873696) (lf 140200551866543) (lf 140200551866543)) (node (lf 135254830006422) (lf 15435907174) (lf 135254830006422) (lf 135254830006422))) (node (node (lf 1269899) (lf 2040055) (lf 102261695742010) (lf 1269899)) (node (lf 22542605918217) (lf 3408249) (lf 22542605918217) (lf 22542605918217)) (node (lf 55530505183301) (lf 14227767336) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321741) (lf 119852807651368) (lf 6510321741) (lf 6510321741))) (node (node (lf 11879456905) (lf 1007709) (lf 7305604282303086018568) (lf 11879456905)) (node (lf 16040452263) (lf 1138695) (lf 16040452263) (lf 16040452263)) (node (lf 57730333745161) (lf 14630469684) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504007363) (lf 1035944469373550632) (lf 15504007363) (lf 15504007363))) (node (node (lf 711652314142883974) (lf 3309867) (lf 6272631652368769122316) (lf 711652314142883974)) (node (lf 11437512780695877238806) (lf 17046790270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12470404363979179180050) (lf 13422641224) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 13355992209000575549514) (lf 139646432870444) (lf 13355992209000575549514) (lf 13355992209000575549514))))) (node (node (node (node (lf 1138821) (lf 16040911023) (lf 139646433067052) (lf 1138821)) (node (lf 88520954912905) (lf 3522869) (lf 6272586621870053474326) (lf 88520954912905)) (node (lf 11585104751532957909034) (lf 9328951348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51132995625029) (lf 16643981388) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 319495) (lf 1859763) (lf 1116994970222805046) (lf 319495)) (node (lf 55528894275619) (lf 3424613) (lf 101166076461092) (lf 55528894275619)) (node (lf 175926222913568) (lf 116558433779736) (lf 175926222913568) (lf 175926222913568)) (node (lf 66526426767385) (lf 102258474057768) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 79174300680324) (lf 66528440295513) (lf 1035947768177016922) (lf 79174300680324)) (node (lf 58827831877675) (lf 3219847) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503794375) (lf 16643981352) (lf 15503794375) (lf 15503794375)) (node (lf 140202833862875) (lf 6711328808) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1812127763) (lf 140204243140798) (lf 101164197281800) (lf 1812127763)) (node (lf 12953460881) (lf 12483387450) (lf 12953460881) (lf 12953460881)) (node (lf 58829040083011) (lf 17046683700) (lf 58829040083011) (lf 58829040083011)) (node (lf 1108016365720846534) (lf 7114358824) (lf 1108016365720846534) (lf 1108016365720846534)))) (node (node (node (lf 1204363) (lf 1958065) (lf 139646433263660) (lf 1204363)) (node (lf 2080595991) (lf 3522871) (lf 6272640667264605274138) (lf 2080595991)) (node (lf 1564735) (lf 119856096297036) (lf 1564735) (lf 1564735)) (node (lf 51132995510293) (lf 139652204838996) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1630343) (lf 958565) (lf 6711509046) (lf 1630343)) (node (lf 55528894341157) (lf 3391851) (lf 108857557385286) (lf 55528894341157)) (node (lf 106115288670369) (lf 1035911484024356888) (lf 106115288670369) (lf 106115288670369)) (node (lf 122060489244874) (lf 136347495268392) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1302667) (lf 2040054) (lf 139646433312868) (lf 1302667)) (node (lf 26941055082509) (lf 3441021) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 16643981356) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587295) (lf 1116994970222805032) (lf 17114587295) (lf 17114587295))) (node (node (lf 10182981044251920580612) (lf 3293443) (lf 891787498916200456) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 14228217940) (lf 3959873587) (lf 3959873587)) (node (lf 12249052438445024641036) (lf 819254) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 66527500755045) (lf 1144040757645852712) (lf 66527500755045) (lf 66527500755045)))) (node (node (node (lf 2483200005) (lf 974899) (lf 1116994970222805044) (lf 2483200005)) (node (lf 14966841503) (lf 3522881) (lf 765696604417376282) (lf 14966841503)) (node (lf 140200686117051) (lf 1117009264881107028) (lf 140200686117051) (lf 140200686117051)) (node (lf 135254830104774) (lf 15435874404) (lf 135254830104774) (lf 135254830104774))) (node (node (lf 352267) (lf 8121147495) (lf 139646433263670) (lf 352267)) (node (lf 30239321546787) (lf 3359091) (lf 30239321546787) (lf 30239321546787)) (node (lf 5570601027) (lf 442408) (lf 5570601027) (lf 5570601027)) (node (lf 6241869909) (lf 105557411659816) (lf 6241869909) (lf 6241869909))) (node (node (lf 7600842271574581133446) (lf 1007723) (lf 666607517010395144) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (node (lf 57730333810761) (lf 13422362676) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843360) (lf 126450682921000) (lf 1843360) (lf 1843360))) (node (node (lf 1237015) (lf 3178773) (lf 74773770731528) (lf 1237015)) (node (lf 34638307581975) (lf 1138794) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 66527500738633) (lf 5100699692) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 10000343173) (lf 111830139851395718072385586) (lf 123152013983796) (lf 10000343173)) (node (lf 123708011454617) (lf 3359067) (lf 6494019616045590200356) (lf 123708011454617)) (node (lf 140200551866527) (lf 1144037459715145824) (lf 140200551866527) (lf 140200551866527)) (node (lf 66526963769429) (lf 136354877866086) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1400971) (lf 17114783975) (lf 1116998268757835840) (lf 1400971)) (node (lf 57727112241189) (lf 3424633) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 15033172008) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 123151745187880) (lf 6241820749) (lf 6241820749))) (node (node (lf 11879587985) (lf 208915397509212) (lf 828752500516749320) (lf 11879587985)) (node (lf 16040583343) (lf 1138728) (lf 16040583343) (lf 16040583343)) (node (lf 13490503876) (lf 15033172020) (lf 13490503876) (lf 13490503876)) (node (lf 15504007331) (lf 123152013983784) (lf 15504007331) (lf 15504007331))) (node (node (lf 1253401) (lf 3375413) (lf 7010501415318493364236) (lf 1253401)) (node (lf 16644571321) (lf 9328558120) (lf 16644571321) (lf 16644571321)) (node (lf 1745107) (lf 136352864600136) (lf 1745107) (lf 1745107)) (node (lf 13355992209000575352874) (lf 6711328812) (lf 13355992209000575352874) (lf 13355992209000575352874))))) (node (node (node (node (lf 1335429) (lf 17114718415) (lf 123152013983788) (lf 1335429)) (node (lf 101715631349909) (lf 3359031) (lf 6272631657866327261206) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 136348770959412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133264076869) (lf 123159530176596) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 1122439) (lf 1728691) (lf 1008916274136809526) (lf 1122439)) (node (lf 29140078370853) (lf 3457381) (lf 101166210678822) (lf 29140078370853)) (node (lf 106115691389105) (lf 10201415704) (lf 106115691389105) (lf 106115691389105)) (node (lf 51133398278219) (lf 5100634152) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 9463480452) (lf 13872496543863466164312) (lf 1035951066443448416) (lf 9463480452)) (node (lf 90067113590792198824411146) (lf 3375485) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 426028) (lf 1646665) (lf 1646665)) (node (lf 17114603743) (lf 102261292744744) (lf 17114603743) (lf 17114603743))) (node (node (lf 10134659219) (lf 140203706269886) (lf 101164197412872) (lf 10134659219)) (node (lf 105564995960976) (lf 12886040640) (lf 105564995960976) (lf 105564995960976)) (node (lf 58829979623499) (lf 622646) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071983720075411622) (lf 136347495727144) (lf 1071983720075411622) (lf 1071983720075411622)))) (node (node (node (lf 1335435) (lf 1949872) (lf 6711328820) (lf 1335435)) (node (lf 10805829783) (lf 3359035) (lf 6494019610548032061466) (lf 10805829783)) (node (lf 35738356244535) (lf 123154631229516) (lf 35738356244535) (lf 35738356244535)) (node (lf 14295908548) (lf 136354072559706) (lf 14295908548) (lf 14295908548))) (node (node (lf 110511187435657) (lf 958549) (lf 136347495530550) (lf 110511187435657)) (node (lf 11074289796) (lf 3457387) (lf 108858631127110) (lf 11074289796)) (node (lf 106115624272048) (lf 1035911484024848408) (lf 106115624272048) (lf 106115624272048)) (node (lf 122060489179290) (lf 139646432804904) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1433739) (lf 16712122552) (lf 101166076616740) (lf 1433739)) (node (lf 3288719399) (lf 3473789) (lf 3288719399) (lf 3288719399)) (node (lf 57730333745223) (lf 17046683692) (lf 57730333745223) (lf 57730333745223)) (node (lf 1843422) (lf 105559827677224) (lf 1843422) (lf 1843422))) (node (node (lf 117108257235077) (lf 3449251) (lf 891787499989942280) (lf 117108257235077)) (node (lf 1387172460461703204) (lf 14630871130) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 13893198023) (lf 868406) (lf 13893198023) (lf 13893198023)) (node (lf 57731273498665) (lf 139646433312808) (lf 57731273498665) (lf 57731273498665)))) (node (node (node (lf 4630683653) (lf 1007715) (lf 105559827677236) (lf 4630683653)) (node (lf 1318945) (lf 3547567) (lf 6272631663363885400096) (lf 1318945)) (node (lf 140200686117039) (lf 1008926172627337306) (lf 140200686117039) (lf 140200686117039)) (node (lf 122059885166742) (lf 868452) (lf 122059885166742) (lf 122059885166742))) (node (node (lf 614411) (lf 8121147447) (lf 1144040757645852726) (lf 614411)) (node (lf 95668720124038) (lf 3391859) (lf 95668720124038) (lf 95668720124038)) (node (lf 13624729795) (lf 13422362664) (lf 13624729795) (lf 13624729795)) (node (lf 6241869901) (lf 5100699688) (lf 6241869901) (lf 6241869901))) (node (node (lf 9731940489) (lf 1007707) (lf 666607518621007880) (lf 9731940489)) (node (lf 16040468655) (lf 3441023) (lf 16040468655) (lf 16040468655)) (node (lf 48933703852041) (lf 622644) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913040483) (lf 136347495530536) (lf 6913040483) (lf 6913040483))) (node (node (lf 10256524826167014998022) (lf 3277077) (lf 6051225687487578062860) (lf 10256524826167014998022)) (node (lf 11437512784544503578662) (lf 16644104312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 12885721152) (lf 1728595) (lf 1728595)) (node (lf 66527500738601) (lf 123151745187884) (lf 66527500738601) (lf 66527500738601)))) (node (node (node (lf 13221568645) (lf 2023651) (lf 136347495727156) (lf 13221568645)) (node (lf 123708011454609) (lf 3318163) (lf 7010528450110397169700) (lf 123708011454609)) (node (lf 864796144299262110) (lf 136348770959460) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66526426865689) (lf 16643981418) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1663115) (lf 2089207) (lf 1035933474257403968) (lf 1663115)) (node (lf 57727649128487) (lf 3449251) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 819240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 126450682724392) (lf 1826911) (lf 1826911))) (node (node (lf 792721505079361672) (lf 14093884496544902398014) (lf 828753600028393480) (lf 792721505079361672)) (node (lf 1450033) (lf 1138732) (lf 1450033) (lf 1450033)) (node (lf 13490503816) (lf 819252) (lf 13490503816) (lf 13490503816)) (node (lf 13134604255219359170628) (lf 1035951066443415592) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 48929945346069) (lf 3391797) (lf 891794095985967124) (lf 48929945346069)) (node (lf 16644513944) (lf 9328951336) (lf 16644513944) (lf 16644513944)) (node (lf 14698586323) (lf 14227767372) (lf 14698586323) (lf 14698586323)) (node (lf 13355992207350703931434) (lf 102261292744748) (lf 13355992207350703931434) (lf 13355992207350703931434))))))
set_option maxRecDepth 524288 in
private def p9788 : Prog := (q (q (ReplayFast.packedGroup 6 0x1c6016802700e2053c041814908e501c60a88070810700b4013814f08e901c60a681530965002604380c502a20534041800900e212a2062c087013b00b406240878012020c04e807183aa021c038409d805a009c23084650292118a004c009019e088418d809d063207c406640098012020a066c0cf04420c6c0668303063a0a4418582bb04fe00ca062c0c502ae056425840c5895a056c2574083810600b401380f508a5020e062814d0105031601380c508a9033e07c80cf0442009c0828470813b090404e40f9819e040c07c815b005a12b207cc22101f204160d082f6820705440a980cf096503d6240815b08fd01ce0f5821f03cd0026004800300e5033e07a815902ae033c07cc02d096103d60ba822101ea068418840f5819e009c016846c819f05340a58149004e11d2038c009000601c2028c0510561033611f809c819309fc07740c5805a009c22b814b08a502d613e80ee815f00e4077409d805a00a40be819881170a5416c408382a6120a03dc0a1055901960e381ce80b30aec15181de8093080c11e8260808f07640ef40438222048a010c021008d003e118800e800b00141724041847a09c2002c04105f20014128404185c60b7c020808105de0bac179822b04b206dc146829b013a0bd2020c2df00820bc417682eb01da08ac12c81bd051a0a6c17a80c500b2043408982fb02fe0bbc0bc81ab03fa06fc100826680830b7c02080810456096417781b304ba0a1417982e1015a02e2020c2e3046e08ac12c82ed0372067415a4005800a0b7a01fc0f1050a0b041254039853e0a0a019c0e901e1001600282e4801b090413b4005801a0014094812d0105003e11d80b8800b0034002800f015e032403d8105009e003c156803f007200cc01e82f503621274250847b0932125c24380cf05c60b6c16e82eb02c6059402080430116019405a804881930414027800f055a00f409381b101f20b8a03dc105009e003c156803f007200f401d8479090a1234249807b0912033424781270922125407a816b0611020e002800f015e013c1568039007a0b8c16e82e1014e020c07c810308fa032425141b18362029c05682fe83630bf40548304835f07640f0417f807e00ec0e281ae820b031417a40f9893e121c07a8498810300fc01d8080813b0764062816703fd020e01c803d007611dc24480c9091502060bf81b080f7001400780ae801b003403ac22105f1016612c8104801b11bc177805905960b9400682e300ea08dc076822b04b20bb417381b5021e03e41358288801b013400682e500f601d4040809d03a2020c0df82e3046e03b417d8113050209bc16b408180b20b9417182cb010109d6142828e810308ac12c82f105da06cc0ce827480b30b9403a806b0102043402c82e28107071c0e8405980b20b82040c081001a013403d808300d60b9403a813105c60b84173810f00b111be01f803b030206c202cc23701da03c402c80f8851f0b041244105818a0a34147810480bb0174048805488d712dc12442d583b2078a162c22b04eb0b1425a4017802e09d2169c09d03a90b460eb81e0859f03a414280ee832305fc0c842cd81d2044407c42a7843a0a9c0ff42cb82fa0642164c139031d0b0e15d824a835b05fc0d642bf8412015215bc25d0422092a01bc1c904c900d601b803505650ad6162824a856707640ff401b80360112158c00901110abe11f8262855705f40c742a5840e09820cdc23f038e0992049c09300f5037604a80dd033509d60c5806c80ef01dc13a427384e602da13ec16904f90a8611f826084f312ec0f14085847e071c130407784f201da02cc28704f9007602c8085003a00c212fc25304bd07fe12a81fe83f709540fd41e3845a078a078c23101e103ce11880f281df08c4077424984560922082c2590209041e12c810683bf08b40ef41e1845a078214bc2bf054909ae165826a852b0a5c14a4285852e0a1214cc2a105310a9e15982ae853f0acc153416985aa05a214dc2d5055503ae15880ea84bb0b4c12e426d85a20972135c2c904b90876167825c82f70b3412e4169856a0872075c29b02f500061368000816f09ac000402b805602da05cc23101d5011e01c8046816700fc0b4408f805602e203dc02900f5011601c8044811300ec0444081811e00a404080b2849b093407e4277828a0662139c2b104ed09a616582b704390126000804904e609a213dc29f04f5031e01a80c6852308ac161412581c20492069c2cb052102de06980b6858f0924162c25d05760b2c16442c38466092215ec2bf057903ae07580ee80ef008c03b428f85aa0a3a13cc2c304f10ab601580b68063009c0184273858a09ca059c06700f502c616582ac800f02c400380b2851b0b1c12e42718406098a051c2710519028605080a304510a06119828085170aec13fc2cb04fd097e11c825e850f0b54143428184a6097a11dc25d04760a02125c22b049509be137828b01f1055615f828081c703940718054829f053c238814b08d9053e0aa8473029e11aa0aac155029211ba25dc25d054a08ee15f82cc844308ec126419b82e601520cbc19b0442065a090c25d02420b241658292853b08dc0d1824a835706dc12b81670356097414e82d5058d07f612b816703f912e6115824903c212de15d82a385960a8a25ac22b046e092a123c22b048d) (ReplayFast.packedGroup 6 0x45c12a80e100ea04340888041084100760a880a7050a113c12e4011867e003412180fd0206001c19980f5015a113a006c1030456038c0068011004200a40b0833f045609ac07a82bb065201641de81d5059600740ad400d81c6040c115800d002307dc008817b02aa05441af401184b209540c3808c801b0084014806102fa0514037800d00f601e400840298686095401483b901ea0f62014c33f033a03cc1db83bd005204ac1dd40e38206038c162816184b2095404681610795038e11b81f70282096412a80e3030f10ec0b0c115008102f611b81f70179040e19a81f706d901de19a81f701f201dc207408d84a6095404680e2817b050412a8396804300840fa80bc8043040c1bc401b8042006c0b0416b8456057c08d818703e610fc0b58438830f0f1c0b583ce82cb05940f681f7020a068c1964165830e068c0a14025833a0594012418b83da07dc082819d07b5062621f81f3079d05960f983d88297052c0b2414382860f720c3c32b03e60cba08dc243023505961f481f30895057e09481ed03ee04fc1ea414b83da07dc1f6414383e6111a02ac06103aa01540e74131828a007a095c061039e05b40ea81c3013e009c016816480ab027c0958055041d016e02d815a822f0ed40fb8416820707e419f4073828601ca071c25304aa113206ec22106fa0de41aa814f066d00de11f803681270764049404d809a037202ec0b301c5000e001805c8023000c00840e3800604c206ec003022d035e00180d680ab000c06e402d8006038a013c0550007000c016802702bd017608a803b00b901ee1128223044e07a403d8102826304c408b82ae826f04dc0a5416d83aa02440e7413f83760cf208dc11b068a07b41a0411b83de07dc1ce4113815202ac1fd40c9821e0322059c23f02d901a608d8068805306d401440778462044a022c1c9008a02cc0d6406f80de04fc0c94067845601da018c19900ce00c20c1c237030308ac163405d822a01740ab416f8462087412e829f050a05ba0bfc0ad054609fc0b7c16f03c104c608b811901ad0176098812f00ba098a04ac0950081030e10b84b8818308ec0a840bd83ee0cda05dc0bd094a129c05d8466817b030c06080bd08b9030e24d80c308bd047e0dc833a80eb08ac090406180ea0bcc0fb82dc809f013c18781b30619013e0db81bb062d010e0218060809b013c0268005023d021e023812305520854043414f83ee053a0bcc1b9071105de0e482a082eb08dc13a807082970ef420e80a907ed04de0a58137080d05be10d80ee82db072c152416b84b204820b3c0ad015d053e05580ae80bb05cc02e4119847e0734132410b8466053a084c3ff07e602ac1d2408b8466048a021c08b0085041e1f383c1015a0eb207dc0a70152107a07cc0f9081e029c1fe40f9815602a41f840ed863e0c040568306819303b40834025888e11040ce84488047008c01280fa815f032410980ae8193032412440a1846203e2047c0a1011d03de0dd826a807f00fc0c840d981da043c07b409d84620272044c22d04d501a613180d90212042c034808881af081c15f405d81ae017208bc119022e01520b2c205041d02d611c82cc812708dc05a40318332024c0ca401f82be007c018414f815a053a0b1c1d903f5002609c800882bb0454099820d04c5056608a819a827b046c10482628213046c0ac8108815f02bc0f04011848208a40ed801081e7095411680ad02f6055414b80f2816b02b411680b502ee02b407480ef05060a7c09e410583da07dc1ef40f9846e041201cc0f9030e062401c40f385aa062c079402984aa00a205ac0e9016900a60b3802881b7095c12a8442819b08b4066407b81b601ea0adc14502bd002e0a2800a8227056c14280ef0432085415a403d8466044a01dc03b007a042a0adc2c1056d056606c826282af04541324153814e03ba01fc06b007d05460538070829f0a44064c4b90576086c06440af842a02ba0a6c39b00120e5a0a5c0ad01560ea207ac0ad01e9052605680ab0759051e1c981b3071d050611582b4827b0b240f14137814e0f7201cc03905a904b61c281bb072504a61c881bb0705049e1ae81bb06ad03d611880f4824711ac0234113846a08dc21b410581d209a41614103844608940f2401381d2004c077402b83ba00aa01cc03901e503e612582bb054609fc16a818d01e5032e056807181d203ba014c13d045e09b40bd807105320a5c0b680cb005103d6167825c81e303c41bf81bb070d03c60de81b90701033e11882b4816704dc0b780b2803f057400f815e819b09540ec80c58976078204ec22b045a107a046c1f707dd01de1298076810f0a14078407784d60aec148400380060ba2038c25503b20a9a036c233046e1042004c1ed00110186088825e80b308ac14e40578462096410e40518382073a025c1ef01520b42022c23f030207240ca4029827a0b5200dc057003500460ee80108027004c014834701560d22014c0a701520d7a009c331067e02b4199400b84820792004c23503ae0164124400380e20274004802d004e11b4013802d028e002c00180130306062c0a084688027009c016802908b201fc035806d0026114402580030089004e013802d00521164030805108b6023403b801280db00b40148191032e0704110831303420c52009c01300d9020e124828b01e1)) (q (ReplayFast.packedGroup 6 0x94c013403b824200ea000c0010731001e000800680a700041ce40058002001200fc001003d013e00080ec809300040a34047800204b2022c001085d010e0008402807b000420d403b800210f201cc001068900de000834c806b000420a403380020f82018c001084900be00083cc804f00041d0402580020f5a011c00106c5008600083c0802300041b8400d80020e7a001c115006e000c04d823f022a00ec0ab8263004a0032001c221047e03fc0014007800e004200ec0950091006e0008221071d0066101820e801b024400640178276006a009c02301e1004600284a4801f08c4060400d82e6009a002c107000a03ec0a483f8800b0f9c07d840a80030014000400984b2005a002c00d000a003c00880210012053c01c801c801300440028021024e004c1d980090761004e0028011024e003c01080190152004a00cc3f1046e006200ec167074a00241d140198302004c12c80a90211003e00281290022008400783c700120f12007c129005e006411b80f9001e108a00cc129005e04a40c0801d003100be2078009082500861218115007608fc059805d00aa000c01680ff013604ca002c0050021006612c83fe802700bc00c818080230034009822b004200c4022825305220aec008825307520e9c02183a28063004c01080310226011c017807502de0fea018c0130062008414882bb0216094c09380888063004c0108031029e0fd2018c013004208cc1298031026e02bc1fb4021804200f4022402180660a4415d827f004200d4200402185220aec13f823304a600c409b841d00e210c2009c02100260112010c021009e0d3c023c04702fe0d92023c2bb008d013e0108033884210d4019840c808f09240b3806c8023042c00883bc808b0ebc1f48167078500f61ee83d30376019a01ac41902a210b2009c2910576004c198817f066500860098067029e0144010401385220aec13f836d00260d7a008c0f7076d00160e3808502b2001400881d2803b092415d827f02a2054c00e82190301004604c80108067029c0ba4029841601ca00fc38f036e0e1200dc22d04f100661098017845a0312008c09f01ad0006008800106dd005612c817a802300041b6800d0002005c00a801100ca0b2c155806b0272007a00bc001003a00560008255001a0d44115817b057a092410a815501de03e4022400180020d8411b800d04920aec13f834b02a20d0a004c259030500060048017046e003412482bb04aa08ac135801900fa0034014801b002a000200bc017001a01bc12a8182802f0b2c035800d002d00c60dd818080470204027402186ae06dc1ad4001801a000411b82550052033a00bc23704920aec13f803306a500260048327001200840cf838b00420694004837b055604e4018814c8013005c19080170042067c1b480210346069400b800d00120aac0328139004610a4045842a80470aac09c8065006200f4091836c803f048c043823308210026218842700620aac0048432802f09540068237006a005c0c0801f0649005611b8249057609fc019817505720a1c07480230029005e010800d002e00d4023819f06b2067c11b824905720a1c074808300fe02d4032838c808f067c1ba4035846e003412482bb003309fc15182ab059604e403580470031005e01081a3033e0e1c010800d00a5005600a8249057602c412a822b03b200d409180a504d2018c09a8273002d014e0d1823704920aec13f82a302fa0b2c0c7806b027200cc023841c809b02ac0384045878a0e8c0b383b08043090c080800d09550066019835e800308dc12382bb054606bc02380b105720a1c069827f04aa033c0658001096a0ae412a823701d200840674001803200d40ec8255046e03a401980a50142008c09a8063000202dc13d80eb034e06a40b182b30192034406340438376060a01fc115009900be10880c2804b014c034400f84b2003a010c22b03b2048c0c28168803f06f4191401b86b206f41ab400d803e019400d800d0042009400f803f008a01e40b2817d047e023c05982450486018400380fd0206010c02a813d004e00bc02c404382be08ac03d825d0146010c08780d902d6046c05f833e8037007c0328021001a007c030803f02ca006c02e809b01ca00bc02f403f801a00940af8077011a08dc10c825500f200fc1b0408d82be0b1403b407984ae095406d81ed0889015608e8118804b007c032800d00f201540128077046e02f40a0825507d607b41f240598176046c19f405582f207dc08f404380860f1c0f683c8808707dc0f98438803f00340a5801f001a01640e781d5037e025c03d80430205007e0108059039e01840ea809f02da0b4c02a8243003e03fc0b8802d025d016602c800d02950166006805880f706240f681f707a1016602c810300f607cc0f6833e80f701ec0fb839480f7094c1df83e301ea0eaa012c18b0486009403cc105028501d620281bb081100c6120814502fa00c4165406f86ea06f41b94059825207dc01cc13f067100a61c481bd070500761b381bb06d500461b481bd06cd00360068011004200740fb836d06be04a40a881d504fe025c149812506ee0b4c04f8130803b0cd419f8343066608dc12d80ad012600e419d4011803a0cc2006c00d002200760fb834880230cc4006c243001a03f4003822b020600440fb801d06c2) (q (ReplayFast.packedGroup 3 0x24000400584420012004c1ef007100160058053000a00f4012804500860544141829f00960002002c0050002002c029809d00ca00241418155053e0b440f78033005e06ec00a40098002002c02981d700ca00341ae8021006a06ec0f78008801b0004009804d0019004e000800b00a6075c00981e1053e0194019802f0376015a009c00b00a607bc05c802e801b02e4018400b8032003402082030026039401f800b005600a2009c00d0082035402d80e6801b080c0bb801301ba037c020810d003a019400d8257016600b4110800d000a0124000809d03b2005c01d401380ca004c0308221001a000402780cc804f) (ReplayFast.packedGroup 1 0x442008c0008011004e000c01b800f0071000e0238051003d0006002823f00160004001815c80030934127800700a6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9788 : (runProg 5 (evenMask 217) (s9788,get4 s9788 0) p9788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h116 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s9788 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2825,(R (R (R Z5262 u86 86) u102 102) u114 114),(R u1 Z18 1)⟩,⟨Z573,Z3566,(R Z7156 u116 116),Z573⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z4248 u86 86),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5005 u14 14) u78 78) u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z2956 121),(R (R Z5407 u90 90) u114 114),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z3763,Z7506,(R u65 Z851 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z4736 u14 14) u78 78) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2259,(R (R Z5056 u14 14) u78 78),Z2259,Z2259⟩⟩,⟨⟨Z263,(R u121 (R u107 Z3058 107) 121),(R Z5774 u114 114),Z263⟩,⟨Z980,Z3864,Z980,Z980⟩,⟨(R Z1760 u102 102),(R (R (R Z4916 u14 14) u78 78) u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u107 Z2428 107),(R (R Z5086 u84 84) u90 90),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3258 u125 125) u128 128),(R Z6841 u28 28),(R u1 Z389 1)⟩,⟨Z1193,(R (R (R Z4060 u14 14) u78 78) u90 90),Z1193,Z1193⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R Z2582 u54 54),(R Z5176 u84 84),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z2860 120),(R Z5297 u86 86),(R u65 Z25 65)⟩,⟨(R Z647 u78 78),Z3574,Z7308,(R Z647 u78 78)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4328 u91 91) u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2149,(R (R (R Z5015 u14 14) u78 78) u114 114),Z2149,Z2149⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5448 u91 91) u114 114),(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,Z3783,(R (R (R Z7759 u28 28) u104 104) u108 108),Z877⟩,⟨Z1638,(R (R Z4752 u84 84) u90 90),Z1638,Z1638⟩,⟨Z2302,(R (R Z5066 u84 84) u86 86),Z2302,Z2302⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3093 u28 28) u64 64),(R Z5855 u114 114),(R u7 Z317 7)⟩,⟨Z1079,Z3874,Z1079,Z1079⟩,⟨Z1823,(R (R (R (R Z4931 u14 14) u78 78) u86 86) u114 114),Z1823,Z1823⟩,⟨(R u107 Z2439 107),(R Z5110 u84 84),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u65 Z430 65),Z3319,Z6856,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z4074 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R Z4956 u14 14) u78 78) u91 91),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2663 u116 116),(R (R Z5182 u84 84) u114 114),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2938 57),(R (R Z5326 u90 90) u91 91),(R u65 Z34 65)⟩,⟨(R u71 Z740 71),Z3591,Z7334,(R u71 Z740 71)⟩,⟨Z1560,(R Z4546 u102 102),Z1560,Z1560⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z5036 u14 14) u78 78) u114 114),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩⟩,⟨⟨(R Z188 u84 84),(R u62 (R u57 Z2972 57) 62),(R (R Z5488 u91 91) u114 114),(R Z188 u84 84)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z3823,(R (R Z7828 u108 108) u116 116),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R (R Z4904 u14 14) u78 78) u84 84) u86 86),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z6724,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z3878,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1827,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z1827,Z1827⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5122 u84 84),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3339,(R (R Z6874 u104 104) u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4096 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u71 Z2021 71),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2674,(R (R (R Z5193 u86 86) u90 90) u91 91),Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z2944 57),(R (R (R Z5367 u90 90) u102 102) u114 114),(R u1 Z45 1)⟩,⟨Z794,Z3677,Z7489,Z794⟩,⟨Z1589,Z4654,Z1589,Z1589⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R (R Z5045 u14 14) u78 78) u114 114),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 Z3031 57),(R Z5572 u114 114),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z3858,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1712,(R (R (R (R Z4910 u14 14) u78 78) u84 84) u102 102),Z1712,Z1712⟩,⟨(R u62 Z2360 62),(R (R Z5078 u84 84) u90 90),(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u71 Z365 71),(R u62 (R u57 Z3131 57) 62),Z6757,(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z3886,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1837,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1837,Z1837⟩,⟨(R u57 Z2512 57),(R (R Z5151 u84 84) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u107 Z523 107),Z3422,Z6920,(R u107 Z523 107)⟩,⟨(R Z1364 u28 28),(R (R Z4116 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2089 57),(R (R (R Z4996 u14 14) u78 78) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2686,(R (R Z5206 u86 86) u90 90),Z2686,Z2686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2856 120),(R (R Z5266 u86 86) u102 102),(R u65 Z19 65)⟩,⟨Z575,Z3568,(R (R Z7165 u104 104) u116 116),Z575⟩,⟨Z1461,(R Z4286 u90 90),Z1461,Z1461⟩,⟨Z2136,(R (R (R (R Z5006 u14 14) u78 78) u102 102) u114 114),Z2136,Z2136⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2957 121),(R (R Z5425 u91 91) u114 114),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z3776,Z7513,(R u65 Z853 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z4740 u14 14) u78 78) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2261,(R (R (R Z5058 u84 84) u86 86) u91 91),Z2261,Z2261⟩⟩,⟨⟨Z266,Z3071,(R (R Z5824 u114 114) u117 117),Z266⟩,⟨Z986,Z3866,Z986,Z986⟩,⟨Z1797,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z1797,Z1797⟩,⟨Z2429,(R (R Z5087 u84 84) u90 90),Z2429,Z2429⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3259 u125 125) u128 128),(R (R Z6843 u28 28) u104 104),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),(R (R (R Z4064 u14 14) u78 78) u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1874,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1874,Z1874⟩,⟨(R Z2585 u54 54),(R (R Z5178 u84 84) u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2868,(R (R Z5301 u86 86) u114 114),(R u65 Z27 65)⟩,⟨(R u7 Z710 7),Z3575,Z7309,(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4342 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2151,(R (R (R Z5017 u14 14) u78 78) u117 117),Z2151,Z2151⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u62 (R u57 Z2966 57) 62),(R Z5453 u91 91),(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,Z3801,(R (R (R Z7764 u28 28) u108 108) u116 116),Z879⟩,⟨Z1640,(R (R Z4762 u84 84) u114 114),Z1640,Z1640⟩,⟨Z2316,(R (R Z5068 u84 84) u86 86),Z2316,Z2316⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3094 u28 28) u64 64),(R Z5856 u114 114),(R u71 Z319 71)⟩,⟨Z1082,Z3875,Z1082,Z1082⟩,⟨Z1824,(R (R (R (R Z4933 u14 14) u78 78) u86 86) u117 117),Z1824,Z1824⟩,⟨(R u107 Z2444 107),(R (R Z5111 u84 84) u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z440,Z3323,(R Z6864 u104 104),Z440⟩,⟨(R u57 Z1242 57),(R (R (R Z4080 u14 14) u78 78) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1928,(R (R (R Z4959 u14 14) u78 78) u91 91),Z1928,Z1928⟩,⟨(R Z2664 u116 116),(R (R Z5183 u84 84) u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z2939 57),(R (R Z5334 u90 90) u114 114),(R u1 Z40 1)⟩,⟨(R u71 Z749 71),Z3615,Z7337,(R u71 Z749 71)⟩,⟨Z1566,Z4562,Z1566,Z1566⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5040 u14 14) u78 78),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩⟩,⟨⟨Z194,(R u57 Z3019 57),(R Z5489 u91 91),Z194⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z3830,(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 Z2351 62),(R (R Z5074 u84 84) u90 90),(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u71 Z330 71),(R u62 (R u57 Z3125 57) 62),Z6741,(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z3879,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1828,(R (R (R Z4939 u14 14) u78 78) u90 90),Z1828,Z1828⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z5142 u84 84) u102 102) u114 114),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z3384,(R (R Z6876 u104 104) u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z4100 u14 14) u78 78) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u71 Z2023 71),(R (R (R Z4980 u14 14) u78 78) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2675,(R (R Z5194 u86 86) u90 90),Z2675,Z2675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z2946 57),(R (R Z5371 u90 90) u102 102),(R u65 Z62 65)⟩,⟨Z801,Z3703,(R Z7491 u28 28),Z801⟩,⟨Z1594,Z4666,Z1594,Z1594⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 (R u107 Z3047 107) 121),(R (R Z5573 u114 114) u117 117),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z3859,Z973,Z973⟩,⟨Z1724,(R (R (R Z4911 u14 14) u78 78) u84 84),Z1724,Z1724⟩,⟨(R u62 Z2362 62),(R (R Z5080 u84 84) u90 90),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 Z366 71),(R u62 Z3182 62),Z6772,(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R Z3898 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1838,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1838,Z1838⟩,⟨(R u121 Z2547 121),(R Z5152 u84 84),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z540 u91 91),Z3524,Z6947,(R Z540 u91 91)⟩,⟨(R Z1365 u28 28),(R (R Z4120 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2105 u43 43),(R (R (R Z4998 u14 14) u78 78) u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z2740 u54 54),(R (R Z5207 u86 86) u90 90),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z2858 120),(R (R Z5267 u86 86) u102 102),(R u65 Z20 65)⟩,⟨Z583,Z3570,Z7176,Z583⟩,⟨(R Z1469 u30 30),(R (R Z4292 u90 90) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2141,(R (R (R Z5010 u14 14) u78 78) u102 102),Z2141,Z2141⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2962 121),(R Z5429 u91 91),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3778,(R (R Z7529 u28 28) u116 116),Z873⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z4741 u14 14) u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2262,(R (R Z5059 u84 84) u86 86),Z2262,Z2262⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3079,(R Z5828 u117 117),(R (R Z294 u78 78) u86 86)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,⟨(R u107 Z1799 107),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2430,(R (R (R Z5096 u84 84) u91 91) u114 114),Z2430,Z2430⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3260 u125 125) u128 128),(R (R Z6844 u28 28) u108 108),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),(R (R Z4068 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1877,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1877,Z1877⟩,⟨(R Z2660 u116 116),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 (R u118 Z2908 118) 120),(R (R Z5302 u86 86) u114 114),(R u65 Z28 65)⟩,⟨(R u7 Z716 7),Z3579,Z7320,(R u7 Z716 7)⟩,⟨Z1553,(R Z4524 u102 102),Z1553,Z1553⟩,⟨Z2154,(R (R Z5020 u14 14) u78 78),Z2154,Z2154⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5458 u91 91) u102 102) u114 114),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z3803,(R (R Z7823 u104 104) u108 108),Z882⟩,⟨Z1649,(R Z4763 u84 84),Z1649,Z1649⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5071 u84 84) u86 86),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z5859 u114 114) u117 117),(R u71 Z324 71)⟩,⟨Z1088,Z3876,Z1088,Z1088⟩,⟨Z1825,(R (R (R Z4935 u14 14) u78 78) u86 86),Z1825,Z1825⟩,⟨(R u107 Z2446 107),(R Z5113 u84 84),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R Z462 u14 14),Z3325,(R Z6865 u108 108),(R Z462 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z4084 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1949 u54 54),(R (R (R (R Z4960 u14 14) u78 78) u91 91) u114 114),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2668,(R Z5186 u84 84),Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z2941 57),(R Z5338 u90 90),(R u1 Z43 1)⟩,⟨(R u71 Z751 71),Z3619,(R Z7338 u104 104),(R u71 Z751 71)⟩,⟨Z1583,Z4582,Z1583,Z1583⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R (R Z5042 u14 14) u78 78) u114 114),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z3020 57),(R (R Z5498 u91 91) u114 114),(R u7 (R u1 Z206 1) 7)⟩,⟨Z919,Z3833,Z919,Z919⟩,⟨(R u1 Z1668 1),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2354 62),(R (R Z5075 u84 84) u90 90),(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u71 Z333 71),(R u62 (R u57 Z3129 57) 62),(R Z6743 u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z3881,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1835,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1835,Z1835⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R Z5143 u84 84) u102 102),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z493,Z3412,(R (R Z6879 u108 108) u116 116),Z493⟩,⟨Z1358,(R (R (R Z4108 u14 14) u78 78) u117 117),Z1358,Z1358⟩,⟨Z2041,(R (R Z4981 u14 14) u78 78),Z2041,Z2041⟩,⟨Z2680,(R (R (R Z5197 u86 86) u90 90) u102 102),Z2680,Z2680⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2948 57),(R (R Z5397 u90 90) u114 114),(R u65 Z63 65)⟩,⟨Z803,Z3733,Z7501,Z803⟩,⟨Z1595,Z4670,Z1595,Z1595⟩,⟨Z2254,(R (R Z5049 u14 14) u78 78),Z2254,Z2254⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z3055 121),(R Z5606 u102 102),(R u71 (R u65 Z232 65) 71)⟩,⟨Z974,Z3860,Z974,Z974⟩,⟨Z1729,(R (R (R Z4914 u14 14) u78 78) u84 84),Z1729,Z1729⟩,⟨(R u62 Z2365 62),(R (R Z5081 u84 84) u90 90),(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6796 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2548 121),(R (R Z5172 u84 84) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z546,Z3563,Z6950,Z546⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4128 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5000 u14 14) u78 78),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2743 u54 54),(R (R (R Z5216 u86 86) u91 91) u114 114),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2859 120),(R (R Z5292 u86 86) u114 114),(R u65 Z22 65)⟩,⟨Z584,Z3572,Z7203,Z584⟩,⟨(R Z1470 u30 30),(R Z4308 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2147,(R (R Z5014 u14 14) u78 78),Z2147,Z2147⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2963 121),(R Z5447 u91 91),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,Z3780,(R (R Z7595 u28 28) u116 116),Z875⟩,⟨Z1637,(R (R (R Z4747 u14 14) u78 78) u117 117),Z1637,Z1637⟩,⟨Z2300,(R (R (R Z5062 u84 84) u86 86) u102 102),Z2300,Z2300⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z3092 u64 64),(R Z5838 u114 114),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1044,Z3873,Z1044,Z1044⟩,⟨Z1818,(R (R (R (R Z4921 u14 14) u78 78) u86 86) u90 90),Z1818,Z1818⟩,⟨(R u107 Z2433 107),(R (R Z5109 u84 84) u114 114),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3261 u125 125) u128 128),(R (R Z6846 u28 28) u116 116),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z4072 u14 14) u78 78),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1879,(R (R (R (R Z4955 u14 14) u78 78) u91 91) u102 102),Z1879,Z1879⟩,⟨(R Z2662 u116 116),(R (R Z5181 u84 84) u114 114),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u65 Z29 65)⟩,⟨(R u71 Z736 71),Z3589,Z7332,(R u71 Z736 71)⟩,⟨Z1554,(R Z4528 u102 102),Z1554,Z1554⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5034 u14 14) u78 78),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩⟩,⟨⟨Z185,(R u62 (R u57 Z2971 57) 62),(R (R Z5462 u91 91) u102 102),Z185⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z3806,(R (R Z7825 u104 104) u116 116),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z4889 u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5072 u84 84) u86 86),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6363 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z3877,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1826,(R (R (R Z4936 u14 14) u78 78) u86 86),Z1826,Z1826⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R Z5121 u84 84) u114 114),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z481,Z3333,(R Z6867 u116 116),Z481⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4092 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u71 Z2016 71),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2670,(R (R Z5189 u84 84) u117 117),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z2942 57),(R (R Z5346 u90 90) u114 114),(R u1 Z44 1)⟩,⟨Z758,Z3620,Z7399,Z758⟩,⟨Z1588,Z4624,Z1588,Z1588⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R (R (R Z5043 u14 14) u78 78) u114 114) u117 117),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u57 Z3022 57),(R Z5502 u91 91),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z3835,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u65 Z1698 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2356 62),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u71 Z361 71),(R u62 (R u57 Z3130 57) 62),(R Z6746 u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z3883,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1836,(R (R (R (R Z4941 u14 14) u78 78) u90 90) u102 102),Z1836,Z1836⟩,⟨(R u57 Z2509 57),(R (R Z5146 u84 84) u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z515 u43 43),Z3417,Z6918,(R Z515 u43 43)⟩,⟨(R Z1363 u28 28),(R (R Z4114 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R (R (R Z4985 u14 14) u78 78) u114 114),Z2083,Z2083⟩,⟨Z2681,(R (R Z5201 u86 86) u90 90),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z2955 121),(R (R Z5406 u90 90) u114 114),(R u65 Z65 65)⟩,⟨Z804,Z3756,Z7503,Z804⟩,⟨(R Z1600 u91 91),(R Z4688 u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2258,(R (R (R Z5052 u14 14) u78 78) u117 117),Z2258,Z2258⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 (R u107 Z3056 107) 121),(R Z5638 u114 114),(R u71 (R u65 Z233 65) 71)⟩,⟨Z977,Z3861,Z977,Z977⟩,⟨Z1753,(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114),Z1753,Z1753⟩,⟨Z2401,(R (R Z5083 u84 84) u90 90),Z2401,Z2401⟩⟩,⟨⟨(R Z386 u104 104),(R Z3234 u64 64),(R Z6808 u28 28),(R Z386 u104 104)⟩,⟨Z1182,(R (R (R Z4056 u14 14) u78 78) u86 86),Z1182,Z1182⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R Z2581 u54 54),(R Z5173 u84 84),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z550,Z3564,(R Z7154 u108 108),Z550⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z4168 u84 84) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2115 121),(R (R (R Z5002 u14 14) u78 78) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2744 u54 54),(R (R Z5229 u86 86) u114 114),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9788 ok9788)
