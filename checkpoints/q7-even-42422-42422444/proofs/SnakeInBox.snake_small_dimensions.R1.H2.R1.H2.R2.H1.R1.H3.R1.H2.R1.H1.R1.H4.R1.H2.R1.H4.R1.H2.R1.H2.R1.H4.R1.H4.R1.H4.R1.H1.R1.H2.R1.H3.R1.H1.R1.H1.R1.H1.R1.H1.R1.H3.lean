import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 123156108132508) (lf 9150503880653881835548) (lf 123156108132508) (lf 123156108132508)) (node (lf 15369543875) (lf 720658412006014998) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260036) (lf 909823886718533668) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342758024) (lf 8265096202707324796972) (lf 11342758024) (lf 11342758024)) (node (lf 5436465223) (lf 8781505937789120135176) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 8191327250706466537534) (lf 16175177933) (lf 16175177933))) (node (node (lf 945840594210685075) (lf 196619) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11216124826914795126824) (lf 102263037837370) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215151174) (lf 7453178241490100633620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523817079)) (node (node (lf 86871888846994) (lf 14227767320) (lf 86871888846994) (lf 86871888846994)) (node (lf 34638576050203) (lf 1117009263874228308) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 7969903249436533407766) (lf 15101304989) (lf 15101304989)) (lf 3211529))) (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 98967321215016) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 1103492972131467326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526599) (lf 8781505954281794551846) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 666609713080860684) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 8781623067663315697738) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087519248530) (lf 15033171975) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 7453376399873705295892) (lf 135804116066455) (lf 135804116066455)) (lf 1117028512710705334)) (node (node (lf 103914386186389) (lf 1117009263874179096) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074925) (lf 9150621006130030886998) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451359) (lf 7453340374375221149722) (lf 69825364451359) (lf 69825364451359)) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 8412679160297501147176) (lf 100617059377319) (lf 100617059377319)) (node (lf 118760544960648) (lf 6272568599774962565128) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642343) (lf 7453367404769078444074) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 103915728511117) (lf 963869284760207412) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586579) (lf 7969669056758351577100) (lf 6107586579) (lf 6107586579)) (lf 140753663541484)) (node (node (lf 963870386419851398) (lf 963862685005709336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309015) (lf 16643981402) (lf 4228309015) (lf 4228309015)) (node (lf 66526426865689) (lf 7010483406417541988374) (lf 66526426865689) (lf 66526426865689)) (lf 14020074998952721350716)) (node (node (lf 4228128799) (lf 1117018059967332376) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 1035951068054077536) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332555735073) (lf 7453277327278972731424) (lf 53332555735073) (lf 53332555735073)) (lf 3293467))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 112161729380396) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 882780298319003656) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723248810) (lf 7305793463174249873470) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 12214845494) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 855760901994168332) (lf 117112149942421) (lf 117112149942421)) (lf 111830139851395718072385586)) (node (node (lf 2214797321) (lf 837768490630152216) (lf 2214797321) (lf 2214797321)) (node (lf 3691323417) (lf 16644030584) (lf 3691323417) (lf 3691323417)) (node (lf 104576584825608357357961242) (lf 7010555464011580047382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018097)) (node (node (lf 14966579351) (lf 7822257242551085383708) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1103489669972656136) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8191264183819008819232) (lf 15369789635) (lf 15369789635)) (lf 3260709)))) (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1026906483659063324) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 855771898385514528) (lf 13758931077) (lf 13758931077)) (node (lf 134156258156740) (lf 104460584468516) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 95118293082253) (lf 3342687) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438747504683) (lf 1116987273641672748) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 7453376393276635529224) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 999906875724660804) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 126452897726488) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 1035930177333149754) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748119) (lf 720657309608706068) (lf 119311441748119) (lf 119311441748119)) (lf 8523800679)) (node (node (lf 1286173) (lf 15301640216) (lf 1286173) (lf 1286173)) (node (lf 94905178115550791936065562) (lf 1026937271729553492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 972859989864153110) (lf 1826911) (lf 1826911)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 112161460944936) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 5460866824533992112136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 8191246172719034187814) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 3228009) (lf 385031) (lf 385031)) (node (lf 59926672416811) (lf 125356405981236) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716473473078771788) (lf 7010429357724455305228) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040911023) (lf 1071975465952673872) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 1080976068271767559) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187621) (lf 14228111444) (lf 3557187621) (lf 3557187621)) (node (lf 9076770979996205891734) (lf 8191264177221939052564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153058410315284696)) (node (node (lf 121506840682637) (lf 1026938369496236056) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 1026943867054456922) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162911) (lf 7453376403172240179226) (lf 123710025162911) (lf 123710025162911)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 8486529186987256873000) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 7969669054559328321544) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 8191264189316566958122) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 3473779) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 1008905281033994292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 7453205258689818394636) (lf 14430134467) (lf 14430134467)) (lf 140753663541424)) (node (node (lf 1677910037) (lf 1116985074618007576) (lf 1677910037) (lf 1677910037)) (node (lf 65425170161703) (lf 131956428636256) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509781) (lf 8191075027137100775446) (lf 123709622509781) (lf 123709622509781)) (lf 2105533)) (node (node (lf 6375596059) (lf 136347898544152) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 1035953267077333092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490649) (lf 7453340377673756033056) (lf 141302345490649) (lf 141302345490649)) (lf 3440925))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 7453232278088559411208) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7969885257028256448574) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 112162668904506) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 7969903243938975268876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023635)) (node (node (lf 1269787) (lf 1026919677798285336) (lf 1269787) (lf 1269787)) (node (lf 8120606761) (lf 1008918473160212556) (lf 8120606761) (lf 8120606761)) (node (lf 6510321755) (lf 7453340372176197894166) (lf 6510321755) (lf 6510321755)) (lf 3162371)) (node (node (lf 18144022470681) (lf 116558702215196) (lf 18144022470681) (lf 18144022470681)) (node (lf 14161600707) (lf 666609718516678668) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 87967910199328) (lf 15504007331) (lf 15504007331)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 9150611967044938924060) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 909818392046288934) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 7453250308979743342630) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520700901422022666) (lf 1026915281496997932) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449862223) (lf 909801898499457032) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574799) (lf 972886378143219782) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840614172431630340) (lf 1080956277062172683) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030800529) (lf 123158993305676) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441649815) (lf 7453232284685629177876) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647)) (node (node (lf 51129505521691) (lf 1032216) (lf 51129505521691) (lf 51129505521691)) (node (lf 104466222637210) (lf 1117009264277127252) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332690034719) (lf 7453205266386399789082) (lf 53332690034719) (lf 53332690034719)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 123156577386536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 7453115184498247565320) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846502) (lf 909818391173873702) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 3260783) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964941) (lf 12080627764) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716473473078771728) (lf 666609716033650700) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856913457)) (node (node (lf 84023517546404981246148614) (lf 774704900767711256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557072917) (lf 126458199326806) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 8191327227616722354196) (lf 53332287348821) (lf 53332287348821)) (lf 140754200461528)) (node (node (lf 8117288054694580748428) (lf 123151745499160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 1117018059967332442) (lf 12684992669) (lf 12684992669)) (node (lf 123160269275294) (lf 909811794104107034) (lf 123160269275294) (lf 123160269275294)) (lf 3227927))) (node (node (node (lf 73735) (lf 3391821) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 9150620980841263448104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 720650709586149384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004648) (lf 7453367408067613327408) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 76972793561100) (lf 48933972369477) (lf 48933972369477)) (lf 1007735)) (node (node (lf 1677910025) (lf 918828887084204056) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 131956697071716) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 82468741087254) (lf 136904298930391) (lf 136904298930391)) (lf 1941693)) (node (node (lf 10805829787) (lf 94568469331996) (lf 10805829787) (lf 10805829787)) (node (lf 105015575691422) (lf 9150666050922397696102) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564941984) (lf 855771897110446112) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211553))) (node (node (node (lf 11342585993) (lf 3424599) (lf 11342585993) (lf 11342585993)) (node (lf 57727112224777) (lf 11543756844) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849541) (lf 765686708812726280) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 909831583702794302) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 972854491232206860) (lf 1761367) (lf 1761367)) (lf 958565)) (node (node (lf 32437673615379) (lf 12214255640) (lf 32437673615379) (lf 32437673615379)) (node (lf 1405189058061565992) (lf 1026932873683042380) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6510321749) (lf 855766399552307222) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 10625473221738958618640) (lf 125354795368476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 720652914447876108) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 1071944679627227168) (lf 57731139264549) (lf 57731139264549)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 1116978477951549468) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 909820591472197674) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7305766428382346068006) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550774955) (lf 100067638165556) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 999873891047030792) (lf 16040714443) (lf 16040714443)) (node (lf 13503584177088541343790) (lf 972888576092667978) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117110136348821) (lf 12214255627) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328720) (lf 136353133035596) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 7969786154746709934100) (lf 118211661586583) (lf 118211661586583)) (lf 16712130743)) (node (node (lf 85837127663781805736280084) (lf 116554273030168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 8412724221582542372950) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 7453232287984164061210) (lf 69825498701855) (lf 69825498701855)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 136350717116456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277897) (lf 7453151213295266594824) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 7010555475006696325162) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3375473) (lf 1302663) (lf 1302663)) (node (lf 90673421238057828838834188) (lf 9150539922645040398388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (lf 13577312605488510992464)) (node (node (lf 118209782210711) (lf 1026906483658555416) (lf 118209782210711) (lf 118209782210711)) (node (lf 16376045716) (lf 15033172058) (lf 16376045716) (lf 16376045716)) (node (lf 53332287348761) (lf 7010456384819777716246) (lf 53332287348761) (lf 53332287348761)) (lf 1007709)) (node (node (lf 8117414157133615890572) (lf 1026943867054456856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216705583) (lf 136347898544218) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 87967909838880) (lf 53332690018385) (lf 53332690018385)) (lf 3162395))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263389532354) (lf 7453205256490795139080) (lf 113263389532354) (lf 113263389532354)) (node (lf 16040878251) (lf 8191264192615101841456) (lf 16040878251) (lf 16040878251))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 7453277316283856453644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007699)) (node (node (lf 2214797333) (lf 1008900880973791256) (lf 2214797333) (lf 2214797333)) (node (lf 135252212498582) (lf 136354877866086) (lf 135252212498582) (lf 135252212498582)) (node (lf 16711950553) (lf 8191102048734865047574) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529118)) (node (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1103463281693196296) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 8191237162221244547104) (lf 6913040483) (lf 6913040483)) (lf 3326241))) (node (node (node (lf 352267) (lf 3359067) (lf 352267) (lf 352267)) (node (lf 7046766601) (lf 8412634126500250615852) (lf 7046766601) (lf 7046766601)) (node (lf 1062970472097464460) (lf 8781442887394336833544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941733) (lf 8781560010671462629438) (lf 1941733) (lf 1941733))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 12483280954) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 7010438369321756573716) (lf 52232641470535) (lf 52232641470535)) (lf 2007269)) (node (node (lf 85232590957989897477251082) (lf 954865381221548056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638710399027) (lf 8486466160781729382484) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820701) (lf 7453376400973216923670) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 123705863954589) (lf 10470015004) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150469) (lf 134700107169812) (lf 55530505150469) (lf 55530505150469)) (node (lf 107598678076773038304280644) (lf 91266444738596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 8265096193911231774748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289283) (lf 134700241387542) (lf 117111747289283) (lf 117111747289283)) (node (lf 134156258156770) (lf 96764002959396) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 9150539918246993887276) (lf 96768366002312) (lf 96768366002312)) (node (lf 6376005711) (lf 7453367386077380771848) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 972881980096708670) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 123151744958471) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 8486529196882861523002) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 7969687075554907602964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147495)) (node (node (lf 102265185861787) (lf 14362001432) (lf 102265185861787) (lf 102265185861787)) (node (lf 32439015923739) (lf 8486511196778003169364) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 8191264178321450680342) (lf 14832804045) (lf 14832804045)) (lf 3227913))) (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 8412526037910170271784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736546106338197510) (lf 909831586588475454) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 7453367402570055188518) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 3408231) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 117659824472116) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 6124985642184786214924) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 999910174930747466) (lf 16175194287) (lf 16175194287))) (node (node (lf 954862087049461892) (lf 15435874315) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 7969885233938512265236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929)) (node (node (lf 88521223348365) (lf 116556688949272) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094074909) (lf 1035945570495938646) (lf 4094074909) (lf 4094074909)) (node (lf 105784551419033653416149022) (lf 7969849208440028119066) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 963862687690440744) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 7010438362724686807048) (lf 13289160840) (lf 13289160840)) (node (lf 62129454243881) (lf 7453376411968333201450) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 927837191354318982) (lf 3359091) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130304007577741) (lf 1008905279020679220) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 7453178237092054122508) (lf 14430150867) (lf 14430150867)) (lf 1153054011731837104)) (node (node (lf 7896026205551422750854) (lf 1008898681950502936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691307031) (lf 1032282) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 7231844335302459260950) (lf 66526963769369) (lf 66526963769369)) (lf 2105589)) (node (node (lf 6375612447) (lf 125352782102552) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 1117015861346893920) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287299617) (lf 792721502327144480) (lf 53332287299617) (lf 53332287299617)) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766631) (lf 116559775957036) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 909801896485879816) (lf 59928551710789) (lf 59928551710789)) (node (lf 130857723052202) (lf 7453367415764194721854) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 9150611981338590085174) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 882782498147827724) (lf 121510599237781) (lf 121510599237781)) (lf 2023669)) (node (node (lf 48930482233353) (lf 12080021528) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120623145) (lf 954875277229064268) (lf 8120623145) (lf 8120623145)) (node (lf 104576584825608357357895706) (lf 7453277321781414592534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018081)) (node (node (lf 14966841503) (lf 9150422815860589019164) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 134699301863432) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 909815092638990368) (lf 15369789603) (lf 15369789603)) (lf 3309861)))) (node (node (node (node (lf 155659) (lf 3326257) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1116978477548650524) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 1103489671583268896) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 111056043720740) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 909801896888844296) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 8191327254005001420868) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 131948911722503) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 1116994970625966138) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881991) (lf 7969714097152671875092) (lf 122610110881991) (lf 122610110881991)) (lf 8523800663)) (node (node (lf 18143888236565) (lf 15435874328) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 9150621005030519259220) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 8781623039076013375510) (lf 53332690034775) (lf 53332690034775)) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036163) (lf 5534653800828964536328) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 909818389563260966) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 3309929) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 126455917625396) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 7231790286609372577804) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080995317645164718) (lf 122052770775120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47832447000599) (lf 117656200593419) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 14362034262) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 8781559987581718446100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754200477940)) (node (node (lf 103914386137229) (lf 1035945568885194776) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 1035951066443415642) (lf 12685107357) (lf 12685107357)) (node (lf 123160269340878) (lf 909811792493494298) (lf 123160269340878) (lf 123160269340878)) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 8855464068462118993960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 7231817306008113594376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 909820590197129258) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 3506547) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 102266795671606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 720652911562194956) (lf 14430134419) (lf 14430134419)) (lf 140753663525040)) (node (node (lf 18143619768329) (lf 810742494416699416) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 747680004066017302) (lf 14564384981) (lf 14564384981)) (lf 2007261)) (node (node (lf 4228112407) (lf 92369446043676) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192430) (lf 9150666049822886068324) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025179297) (lf 855771895499833376) (lf 123710025179297) (lf 123710025179297)) (lf 3490077))) (node (node (node (lf 9740061028098481635332) (lf 3539285) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128485) (lf 126455380754476) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 747672311913824264) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 8191246185913173721150) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 8191264172823892541452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1859795)) (node (node (lf 32437673631771) (lf 1116991671687872536) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120606745) (lf 9150593979034708475980) (lf 8120606745) (lf 8120606745)) (node (lf 6241869909) (lf 855766397941694486) (lf 6241869909) (lf 6241869909)) (lf 3187075)) (node (node (lf 18143888220177) (lf 117658213859356) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235342531) (lf 1103463281961631756) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 8191327234213792120864) (lf 1859779) (lf 1859779)) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3178809) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1026906485403975708) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 909818392448942118) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427989127239) (lf 7453277330577507614758) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994520702000933650442) (lf 1035922480751755308) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929465414) (lf 8781559980984648679432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 8781623065464292442182) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670547) (lf 12080021511) (lf 117108525670547) (lf 117108525670547)) (node (lf 797232803100295312) (lf 125358016593996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 7969741118750436147220) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575)) (node (node (lf 15944730714125) (lf 1008918473160097816) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 1026938369496268886) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690001999) (lf 720660608143589402) (lf 53332690001999) (lf 53332690001999)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3457347) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 125355600674856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 630578719991365640) (lf 15503909063) (lf 15503909063)) (node (lf 1071983720075411622) (lf 8781559997477323096102) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 918833286070501428) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755344) (lf 7969660049559096819724) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856716849)) (node (node (lf 84023517546408279848181766) (lf 837755296490422296) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025196665124454420) (lf 131955757547606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 972858890352525332) (lf 66526426882133) (lf 66526426882133)) (lf 1040507)) (node (node (lf 8117414157133615939732) (lf 125351037190168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 125352782102618) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 972862187813601306) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277079))) (node (node (node (lf 188423) (lf 3408207) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 9150666016837537234984) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 6272613635771236352008) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860044840) (lf 7453376415266868084784) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 7453232280287582666764) (lf 48933972254741) (lf 48933972254741)) (lf 974947)) (node (node (lf 48929945346057) (lf 954857684640038936) (lf 48929945346057) (lf 48929945346057)) (node (lf 104465886920854) (lf 136354743648356) (lf 104465886920854) (lf 104465886920854)) (node (lf 16711885015) (lf 82470351699990) (lf 16711885015) (lf 16711885015)) (lf 1810621)) (node (node (lf 10805829783) (lf 7822194192156302082076) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 1080990362862747750) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564909216) (lf 7453367399271520305184) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244321))) (node (node (node (lf 756683911430455428) (lf 3490135) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670217) (lf 7822338316140471222316) (lf 3288670217) (lf 3288670217)) (node (lf 1062970472097464516) (lf 7010555456314998652936) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315693613) (lf 7969903271426765963326) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570256915) (lf 3408255) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 1071933684510752780) (lf 52232775721031) (lf 52232775721031)) (lf 958549)) (node (node (lf 50031738740763) (lf 1026920777309929496) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511308763640348606488) (lf 1035940072937799756) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6510321741) (lf 7453367393773962166294) (lf 6510321741) (lf 6510321741)) (lf 3260675)) (node (node (lf 87046200935750735069642768) (lf 126454307012636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412128323) (lf 855760903269236748) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930162520101) (lf 792724797103849508) (lf 59930162520101) (lf 59930162520101)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 94569274638376) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151012419) (lf 909823889604427824) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798918) (lf 7453340380972290916390) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828892453707908) (lf 3424613) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745452195) (lf 102266661453876) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 5534689831825006821388) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 111057654382666) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283269) (lf 1080963973643681803) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026295952) (lf 117661971955796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653068487) (lf 7453340371076686266388) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975)) (node (node (lf 85837127663780156267462668) (lf 1008922871206674456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124085) (lf 8486511197877514797142) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938767) (lf 7453250302382673575962) (lf 52232909938767) (lf 52232909938767)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196643) (lf 11275321384) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564253833) (lf 7969660047360073564168) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243941) (lf 7453277332776530870314) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 3408241) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307602444) (lf 963869282344288308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933443) (lf 7010438364923710062604) (lf 5704933443) (lf 5704933443)) (lf 13577312605488510992432)) (node (node (lf 819742003734659206) (lf 1116978477548142616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 15301640282) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 7453178242589612261398) (lf 66526426882073) (lf 66526426882073)) (lf 1007677)) (node (node (lf 1302559) (lf 1035951066443415576) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 1026943868799320160) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 7010510433512864399392) (lf 53332690018337) (lf 53332690018337)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 7969714090555602108424) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 909823888732012592) (lf 16040681643) (lf 16040681643))) (node (node (lf 9731940489) (lf 3506553) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 7969786150348663422988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 811091)) (node (node (lf 1677893641) (lf 1026915279751708696) (lf 1677893641) (lf 1677893641)) (node (lf 3691421737) (lf 15436071014) (lf 3691421737) (lf 3691421737)) (node (lf 1117015867454570708) (lf 747680008495218710) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 14093884496544902529086)) (node (node (lf 12819095707) (lf 810733703289798684) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1103464381204840456) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 7453376406470775062560) (lf 6913024067) (lf 6913024067)) (lf 3178789))) (node (node (node (lf 614411) (lf 3391835) (lf 614411) (lf 614411)) (node (lf 97318121824393) (lf 8855355984270085161004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472097415308) (lf 7453340364479616499720) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941709) (lf 972881979022901310) (lf 1941709) (lf 1941709))) (node (node (lf 10403111059) (lf 92361661284363) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 918836587021303866) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 7453160227091591118868) (lf 47834326425623) (lf 47834326425623)) (lf 2007253)) (node (node (lf 85232590957989897410068490) (lf 1026922976333217816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638710399003) (lf 9150548947436481200212) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241755165) (lf 891795196571336726) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 123705863938193) (lf 7822338307344378200092) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512599404548) (lf 1103503964429336596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304280612) (lf 909820588183601188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 123156108132496) (lf 8412670146501176623132) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295867589) (lf 1103503964563554326) (lf 14295867589) (lf 14295867589)) (node (lf 134155788370116) (lf 891817184522125348) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81000834017446539126980612) (lf 3293535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11812544648) (lf 963864884297777196) (lf 11812544648) (lf 11812544648)) (node (lf 7449747535) (lf 882780299124572168) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 999903577860980798) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004497941) (lf 123151744958475) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 9150611983537613340730) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 7010483405318030360596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121147479)) (node (node (lf 102265051635858) (lf 737304) (lf 102265051635858) (lf 102265051635858)) (node (lf 94905178124558541550665770) (lf 9150593983432754987092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832803997) (lf 909809595080851478) (lf 14832803997) (lf 14832803997)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3162431) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 100066832859176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 134704670769240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 127008828350631) (lf 7453376409769309945894) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 3424615) (lf 385035) (lf 385035)) (node (lf 33538393350187) (lf 12080332852) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 6272559594774731063308) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 8781650089261079969866) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087519248516) (lf 16107044871) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959840787) (lf 131955623329876) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 909808493958610964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121032793)) (node (node (lf 103914654638229) (lf 117653784674328) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094009373) (lf 9150666042126304673878) (lf 4094009373) (lf 4094009373)) (node (lf 105785658228184424395685918) (lf 8191210137324945391642) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 8412724196293774934056) (lf 127005875314855) (lf 127005875314855)) (node (lf 14497136776) (lf 7231799291609604079624) (lf 14497136776) (lf 14497136776)) (node (lf 66527500754985) (lf 909820588586516522) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 98964502954036) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916739) (lf 7969687071156861091852) (lf 14295916739) (lf 14295916739)) (lf 132507124990128)) (node (node (lf 18143619768341) (lf 1026913080728420376) (lf 18143619768341) (lf 18143619768341)) (node (lf 7986405415) (lf 125359358771296) (lf 7986405415) (lf 7986405415)) (node (lf 12691792317210438565912) (lf 7453205264187376533526) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2105581)) (node (node (lf 2080595991) (lf 1117019159478976536) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 8855473108646722584676) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517712) (lf 7231979448788838760480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389))) (node (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 74772159692808) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 882809987549134910) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 9150620988537844842550) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 7453376395475658784780) (lf 119311307415701) (lf 119311307415701)) (lf 2007267)) (node (node (lf 5972959257) (lf 954862082686615576) (lf 5972959257) (lf 5972959257)) (node (lf 8120623129) (lf 8265096220299510841420) (lf 8120623129) (lf 8120623129)) (node (lf 104576584816600607743361050) (lf 7231979443291280621590) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17248952545)) (node (node (lf 8191210140627843104918) (lf 837755301054070812) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 1103503963624030216) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 8781559994178788212768) (lf 1892579) (lf 1892579)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3424565) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 9150593952646429409308) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 134700912476192) (lf 14295801989) (lf 14295801989)) (node (lf 57731273482311) (lf 999910174259494948) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 8855464070661142249516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 7969903241739952013320) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 909835981749305414) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 11275395112) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390276241) (lf 116561923440716) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881943) (lf 8191075026037589147668) (lf 122610110881943) (lf 122610110881943)) (lf 8523800631)) (node (node (lf 18143888236557) (lf 16107044888) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1035944470984310868) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 1071939182069088278) (lf 53332690034767) (lf 53332690034767)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 117659019165736) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503777987) (lf 5903588682303826657288) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 7969903258232626429990) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 3342697) (lf 647199) (lf 647199)) (node (lf 59926403964965) (lf 131953475846196) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716465226540220432) (lf 7305577262904345001996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974385) (lf 999917871512141912) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 8456454151) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074917) (lf 123159664394326) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 972858889278717972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284696)) (node (node (lf 121506572181645) (lf 1117010363385823256) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1117015860944044122) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926440472734) (lf 7969903251635556663322) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 9150611973642008690728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175202411205714526218) (lf 7453178234893030866952) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642281) (lf 8781559999676346351658) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3539315) (lf 5435957261) (lf 5435957261)) (node (lf 1062952877763674252) (lf 837769594705231926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 963886882651390098) (lf 7969714092754625363980) (lf 963886882651390098) (lf 963886882651390098)) (lf 974965)) (node (node (lf 2214797335) (lf 837764092583575576) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322663) (lf 15033417824) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 855766396733521942) (lf 136903762043093) (lf 136903762043093)) (lf 2007229)) (node (node (lf 6375596055) (lf 8412471988117571960860) (lf 6375596055) (lf 6375596055)) (node (lf 105015844192414) (lf 1080989263351119972) (lf 105015844192414) (lf 105015844192414)) (node (lf 1153045214564942040) (lf 7969849211738563002400) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522845))) (node (node (node (lf 9740061028098951421958) (lf 3359063) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 2751766537) (lf 131952938975276) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947084) (lf 7231889363602151653384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 891817186803892286) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 909804097522712588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135256306630866)) (node (node (lf 32437539397651) (lf 98964502642712) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120508441) (lf 8855464088253328293964) (lf 8120508441) (lf 8120508441)) (node (lf 6241869901) (lf 7969849206241004863510) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 53328528777241) (lf 10469720092) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 666609718919331852) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 972865487422292000) (lf 1859747) (lf 1859747)) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3227961) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1035913684658733084) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 909820591069544490) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427989127207) (lf 792724800862027814) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 774704907479523460) (lf 3539297) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745468587) (lf 9150666019036560490540) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 972852292208951304) (lf 13893198023) (lf 13893198023)) (node (lf 13503584177088541540430) (lf 999907975907491910) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 117110136283283) (lf 12080021515) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328744) (lf 126457528238156) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631495) (lf 7453250299084138692628) (lf 122609976631495) (lf 122609976631495)) (lf 16712130791)) (node (node (lf 18143888187405) (lf 1026932871938015256) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366643761306) (lf 1035945568885227606) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825498701911) (lf 909811792090529818) (lf 69825498701911) (lf 69825498701911)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 126455112319016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 5534689829625983565832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 999890383721447462) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (node (lf 33538393350157) (lf 8265060178308352278580) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (lf 62129722695761)) (node (node (lf 84023517546408279781031942) (lf 10469212184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16376103093) (lf 136353804124246) (lf 16376103093) (lf 16376103093)) (node (lf 48934106603545) (lf 8781623037976501747732) (lf 48934106603545) (lf 48934106603545)) (lf 1007707)) (node (node (lf 8117414157133615939724) (lf 136347495645208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576148511) (lf 1117019159478976602) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609909481630) (lf 909815090625413152) (lf 122609909481630) (lf 122609909481630)) (lf 3293463))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 98967589650476) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 7010483398720960593928) (lf 13758980291) (lf 13758980291)) (node (lf 13282196226605860028456) (lf 909823887121399856) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 12214550582) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 7453250294686092181516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974931)) (node (node (lf 5972893719) (lf 963864884028997656) (lf 5972893719) (lf 5972893719)) (node (lf 135252682399910) (lf 15301853284) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101272277) (lf 7305658333195195957270) (lf 15101272277) (lf 15101272277)) (lf 1153055660864929980)) (node (node (lf 12819112095) (lf 9150359765465805717532) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1117019159881777254) (lf 1597507) (lf 1597507)) (node (lf 1153045214430691488) (lf 882793493264105504) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277089))) (node (node (node (lf 106507) (lf 3277145) (lf 106507) (lf 106507)) (node (lf 7046832169) (lf 918828888023990316) (lf 7046832169) (lf 7046832169)) (node (lf 990904631520952460) (lf 7453277314084833198088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315497005) (lf 8191264200311683235902) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 972854492306014220) (lf 52232775720983) (lf 52232775720983)) (lf 958517)) (node (node (lf 85231410240267290920763402) (lf 1116992771199516696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1405189058061467672) (lf 1117004866230616140) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6510321693) (lf 882787995705966614) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 10625756950164884652048) (lf 131951865233436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021443) (lf 1103469879568367636) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 855775192826560548) (lf 57731139018789) (lf 57731139018789)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 8412490009113151242280) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687883331) (lf 909823890007081008) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 8191210143922015158310) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (node (lf 12550758563) (lf 7822257255745224917044) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 5682263784414951669772) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538181550126) (lf 1071967769371213898) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 810733704834072708) (lf 12482723847) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080961228892078224) (lf 14227816532) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 7969849205141493235732) (lf 122609976533143) (lf 122609976533143)) (lf 16577781943)) (node (node (lf 85837127663781805736230924) (lf 1026937269984591896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 9150593984532266614870) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451415) (lf 7453277323980437848090) (lf 69825364451415) (lf 69825364451415)) (lf 3260687))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707747) (lf 8412670153098246389800) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564237449) (lf 5903633718300100444168) (lf 14564237449) (lf 14564237449)) (node (lf 66527500755045) (lf 7453340383171314171946) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 8265105214304626065460) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 7453160222693544607756) (lf 6107619411) (lf 6107619411)) (lf 13577312604388730732592)) (node (node (lf 963857191810515078) (lf 85770362912792) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691405351) (lf 15435874394) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769429) (lf 693636811356061718) (lf 66526963769429) (lf 66526963769429)) (lf 892989)) (node (node (lf 2214846491) (lf 1117015860944044056) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070832541726) (lf 8855473106447699329120) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332689952801) (lf 7453232291282698944544) (lf 53332689952801) (lf 53332689952801)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 9150422824656682041388) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 747672307484622856) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 8781560002974881234992) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 7453340366678639755276) (lf 119311307530437) (lf 119311307530437)) (lf 811059)) (node (node (lf 48929945329673) (lf 1116987273641295896) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691421721) (lf 136355548954736) (lf 3691421721) (lf 3691421721)) (node (lf 52232909840411) (lf 7453250300183650320406) (lf 52232909840411) (lf 52232909840411)) (lf 14093884496544902398014)) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 1103469878763061256) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504023779) (lf 909815091028377632) (lf 15504023779) (lf 15504023779)) (lf 3195173))) (node (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 96768366002312) (lf 9150503889449974857772) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695823) (lf 7969849198544423469064) (lf 1695823) (lf 1695823)) (node (lf 1941677) (lf 999903577189777470) (lf 1941677) (lf 1941677))) (node (node (lf 14161207443) (lf 100064618266648) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 954865381624414266) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 7969669061156398088212) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 102814874558611) (lf 1116994970222805016) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064422427) (lf 1008922871206723668) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 8781541974282720559126) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 88521290514576) (lf 918820091930968092) (lf 88521290514576) (lf 88521290514576)) (node (lf 13758931139) (lf 134700107366420) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076771388835266596) (lf 855780690384781348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375405))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 123156108116112) (lf 9150539909450900865052) (lf 123156108116112) (lf 123156108116112)) (node (lf 15369609413) (lf 855771897982861344) (lf 15369609413) (lf 15369609413)) (node (lf 1099008066820260036) (lf 909831583300042788) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8191237149027105013768) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 1071961172301643838) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 126450682494983) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914660876304) (lf 1026922978078392378) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748167) (lf 7453205263087864905748) (lf 119311441748167) (lf 119311441748167)) (lf 8121147447)) (node (node (lf 102265185853586) (lf 15033171992) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178124558541550665754) (lf 9150611997831264501844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 972859988790345750) (lf 14832738461) (lf 14832738461)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 102265856147496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504854511622) (lf 118755511042136) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941383) (lf 7969885243834116915238) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647179) (lf 3457383) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 123157382692916) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 6493920523659648335884) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 118754235842640) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 7969903248337021779988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312)) (node (node (lf 103914654638221) (lf 1008923970718318616) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 1117010363788755030) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 7453367395972985421850) (lf 123710025162959) (lf 123710025162959)) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360931) (lf 1008898683964227624) (lf 100617059360931) (lf 100617059360931)) (node (lf 14497120392) (lf 7453160220494521352200) (lf 14497120392) (lf 14497120392)) (node (lf 66528037642341) (lf 7969903260431649685546) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 3424627) (lf 1140957193) (lf 1140957193)) (node (lf 1062952877965025450) (lf 9150593965840568942644) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14295916691) (lf 7010483400919983849484) (lf 14295916691) (lf 14295916691)) (lf 1153054011731837104)) (node (node (lf 13745439023113) (lf 1080956277062172696) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498008) (lf 7969714098252183502870) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2105565)) (node (node (lf 4228112411) (lf 126452293746712) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 9150621013826612281444) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517664) (lf 7305766425083811184672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391773))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288670245) (lf 123156845821996) (lf 3288670245) (lf 3288670245)) (node (lf 59928551710733) (lf 74773770305544) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857051963562) (lf 7453376422963449479230) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 792721505079361672) (lf 3441021) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702699) (lf 1035927978309894198) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 909804095912099852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023651)) (node (node (lf 5972893705) (lf 1008905279020367896) (lf 5972893705) (lf 5972893705)) (node (lf 3557105689) (lf 9150539935839179931724) (lf 3557105689) (lf 3557105689)) (node (lf 104576584825607806998102042) (lf 7305766419586253045782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141303889133792)) (node (node (lf 1318945) (lf 112160655638556) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 134699302060040) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 999887084515360800) (lf 15504007363) (lf 15504007363)) (lf 3211559)))) (node (node (node (node (lf 548875) (lf 3473717) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 8486529180390187106332) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 87969185464352) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616135) (lf 111057654333476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 3440993) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520702001000833034) (lf 9150611975841031946284) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 8191264170624869285896) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 8781560015069509140550) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 83418980732527781374738436) (lf 1080956277062172679) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 13690945612) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 909808493555646484) (lf 135804250415303) (lf 135804250415303)) (lf 7986798679)) (node (node (lf 33537319477275) (lf 16643981336) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466222637226) (lf 9150666041026793046100) (lf 104466222637226) (lf 104466222637226)) (node (lf 69825498701915) (lf 7010483408616565243930) (lf 69825498701915) (lf 69825498701915)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 11275026472) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101703) (lf 7231754255613330292744) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365720846534) (lf 8191264187117543702566) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (node (lf 33538124898317) (lf 136351522422836) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901350691461298487312) (lf 7453151215494289850380) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913489) (lf 1071978764487688286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517438318590189256710) (lf 1117015860944044043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074901) (lf 125358687682646) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 999880487445594132) (lf 1777753) (lf 1777753)) (lf 136905708437720)) (node (node (lf 6936696433977169445004) (lf 117656200593432) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 1035953265466703962) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340830) (lf 8191264180520473935898) (lf 123160269340830) (lf 123160269340830)) (lf 3211543))) (node (node (node (lf 882786900221427845) (lf 3342667) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322024707362447494) (lf 8855473075661373751336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12175256455500821782538) (lf 7969687068957837836296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13282160193960349040680) (lf 7453340386469849055280) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (node (lf 1062952877965025420) (lf 112162400469046) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 909804095509135372) (lf 1744981) (lf 1744981)) (lf 958547)) (node (node (lf 48930482233367) (lf 11543085080) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 126459138850916) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 909809593067274262) (lf 15101272279) (lf 15101272279)) (lf 1941725)) (node (node (lf 6375858207) (lf 6641602571436743295004) (lf 6375858207) (lf 6375858207)) (node (lf 105015844126878) (lf 1117018060370149476) (lf 105015844126878) (lf 105015844126878)) (node (lf 1013431976714764448) (lf 8191210140623480274976) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178785))) (node (node (node (lf 11342520453) (lf 3408215) (lf 11342520453) (lf 11342520453)) (node (lf 7046766629) (lf 136350985551916) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 7453250292487068925960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194605) (lf 8781541996272953114686) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 8781559983183671934988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 991349)) (node (node (lf 50031738724379) (lf 837769590141796376) (lf 50031738724379) (lf 50031738724379)) (node (lf 1405152774043533336) (lf 9150611993433217990732) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241869853) (lf 8191210135125922136086) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 53328528777233) (lf 123155772080156) (lf 53328528777233) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 720652914045222924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 999887085186564128) (lf 1876069) (lf 1876069)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 124256223805603) (lf 9150666010240467468316) (lf 124256223805603) (lf 124256223805603)) (node (lf 8412670172895966150788) (lf 1103492970789290026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 7231979452087373643814) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918820095555379332) (lf 3375461) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611234467) (lf 1116987274044571692) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 972852293282758664) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143398363182) (lf 8781650087062056714310) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670533) (lf 12214255623) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855234388183685070992) (lf 131955086458956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631447) (lf 7453277320681902964756) (lf 122609976631447) (lf 122609976631447)) (lf 16712130775)) (node (node (lf 33537319477269) (lf 963886874261880856) (lf 33537319477269) (lf 33537319477269)) (node (lf 104466155389082) (lf 1117010363385856086) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701903) (lf 84669374955546) (lf 69825498701903) (lf 69825498701903)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 131952670539816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564253893) (lf 5903624711100845686792) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720617126) (lf 8781650069469870669862) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (node (lf 59926672416781) (lf 8412670159695316156468) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 666609717644263436) (lf 5839167571) (lf 5839167571)) (lf 62129454063665)) (node (node (lf 118209782145171) (lf 1008892084880637976) (lf 118209782145171) (lf 118209782145171)) (node (lf 134153036538004) (lf 14362329174) (lf 134153036538004) (lf 134153036538004)) (node (lf 66526963769431) (lf 5903651740395191353366) (lf 66526963769431) (lf 66526963769431)) (lf 1007675)) (node (node (lf 8117414155484147122316) (lf 8456454168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705591) (lf 126452293746778) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 87966299226144) (lf 1843297) (lf 1843297)) (lf 3326231))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 7822230229749414133804) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198019) (lf 7231844327605877866504) (lf 13893198019) (lf 13893198019)) (node (lf 16040878283) (lf 7969903263730184568880) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632852) (lf 7010555458514021908492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007715)) (node (node (lf 18143619751945) (lf 94564040146968) (lf 18143619751945) (lf 18143619751945)) (node (lf 135252682399894) (lf 131956831289446) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885013) (lf 7453232285785140805654) (lf 16711885013) (lf 16711885013)) (lf 69826438225983)) (node (node (lf 14966595743) (lf 98966515908636) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1117024657439916144) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7969876233336327274528) (lf 1859683) (lf 1859683)) (lf 3293473))) (node (node (node (lf 221195) (lf 3342681) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 8265060173910305767468) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 7969786148149640167432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974509) (lf 909831585313407038) (lf 1974509) (lf 1974509))) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (lf 2040053)) (node (node (lf 85232590831888008332066826) (lf 12482723864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 8265105231896812109908) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 8191237156723686408214) (lf 6241820749) (lf 6241820749)) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 136349911810076) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 134700106809364) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 909818389160312868) (lf 59930162274341) (lf 59930162274341)) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 8855211866882985787432) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687948871) (lf 909831586185822270) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 855775195645329446) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 112162266251316) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040845519) (lf 5903624713299868942348) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 972888577166475338) (lf 16175194343) (lf 16175194343))) (node (node (lf 954848892909928580) (lf 12482723851) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 7969876226739257507860) (lf 135804653068439) (lf 135804653068439)) (lf 16577650871)) (node (node (lf 88521223397517) (lf 1035944469373550616) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124061) (lf 1026938371241181270) (lf 4094124061) (lf 4094124061)) (node (lf 69825364451407) (lf 7969786158045244817434) (lf 69825364451407) (lf 69825364451407)) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774371) (lf 8265105207707556298792) (lf 127004935774371) (lf 127004935774371)) (node (lf 14497136836) (lf 675614713312362504) (lf 14497136836) (lf 14497136836)) (node (lf 57731273498665) (lf 855777394668585002) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (node (lf 130304007577771) (lf 9150548929844295155764) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107586627) (lf 675616915288408076) (lf 6107586627) (lf 6107586627)) (lf 141303419363505)) (node (node (lf 963870385950048390) (lf 11274616856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309031) (lf 16107044954) (lf 4228309031) (lf 4228309031)) (node (lf 53332287332377) (lf 7969687076654419230742) (lf 53332287332377) (lf 53332287332377)) (lf 761917)) (node (node (lf 2214846487) (lf 123153758814232) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832476190) (lf 9150621011627589025888) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332555800657) (lf 7453250305681208459296) (lf 53332555800657) (lf 53332555800657)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 837764097147093036) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 792708304429416456) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857723248842) (lf 972874282441506864) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 7969849200743446724620) (lf 119311307530389) (lf 119311307530389)) (lf 679987)) (node (node (lf 5972893717) (lf 94566456066072) (lf 5972893717) (lf 5972893717)) (node (lf 8120623157) (lf 16107159664) (lf 8120623157) (lf 8120623157)) (node (lf 104576584825608357357961290) (lf 765694405394120726) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 102265050841116) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 134699301502984) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7969903254934091546656) (lf 1876195) (lf 1876195)) (lf 3227941))) (node (node (node (lf 42334217805837) (lf 3490139) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812544678) (lf 918828890439909420) (lf 11812544678) (lf 11812544678)) (node (lf 5436465227) (lf 8191210127429340741640) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 104460584615998) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 196615) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 9150539925943575281722) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 8191029990041315360788) (lf 65426780905495) (lf 65426780905495)) (lf 2023543)) (node (node (lf 837756402579759250) (lf 13690830872) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115739) (lf 1026937269984641108) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 909809593470238742) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 1008894837821505680) (lf 8265060165114212745244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 1103469879702585366) (lf 14295802051) (lf 14295802051)) (node (lf 107598678076773038304034852) (lf 882802288551657508) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p34716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413e034904d9f861fd27cdc47f00a23e6a825c05108454126058879711ba21542564f419e8202c2823cfc300d1019e028800900cd1e863d080b0a08b1d5c1e1504380960252820c051029604ba81fc5bd1d991dc60288770a07b13f42468779084d3fde0a58ff6a0771e5c058503980a201b281bc0b10f2e23743bf80689e773cec119503582a23d2a80dd01b016140ce77f8304918b239446286e0a063014412b803300c940be1c083baa05b3f0c402502b9e5e01b2814c14b019e097416a8f4aa04f0144033502580a200d403350238b7a12c2810c0b3017a1d5c34d901f8d5a0c6a7a5c0511f22221c3f682310022001c7a54f9180a21e1c3da8f909eff3dfc11b501d81620f0480dc79d105722cc41550198b7a3d560588f5503ed405e1508312a02b03bc0e2807907020d1c0ba8ffd20273e143de4f5b802e02c47ad876ca023221c3fc500f83be0d52806c05b03c2143409e500b838e01dc8054839919e20e2422c82f1089402e1dd8175105a221c3e04fa79f4e02c2804c4811fb9401e3cc80b09d9b02c42588ecd0f2d401617686c0a007037c18950019f8a07c27ffc0b306253ff6077812c85170e041454ffb8ad212f42c585609ff301e4145481d91ca20727fbc051019e06fc0f8812d1feb3e143e94ff391661fda7f8c85f105e1e527f7c28d1fdb02047f5c7f9110e1e4a3bbc77710bd3fa644387749fcf0ba41254fe58e82234c47288e29fc702cc05c8f888efb1df44344fe191e621ee472887a9fbf3e143fa48d591ae23527eec79f016121ce439889311f1218e47288629e6f3cdc3f8475d8e1616543ae4fdb83b60f4a7ecc2f9079d3f5e06e8f7691df23c44778f20950f2a242ce8a869fab0cc41114fd381b63de245fc0b3117d3f461468fcf81623d6c3f94fcd91ba1fc27e5c20d0c3208e27e4c0b11efe3ce27e3c8cf0fd13f163e98fc3919e1e0a7dec05504ba3ef27e0c05301623e0409a481b91e2206a7dfc7f31f1a0c0a7dec03100c93eee46f878c9f733cc41814fb790020c12763c6e10e823b1c4614fb59f621d727d9c6ef1e423ec63a08ec711dd3ebe75d88969f5b01e402a820d1f3a0a343f38fab91be1fca7bfcf7f0fd13ea602a8f9c9f4f1e5c46e878a9ef3010c04a4779908a1dde05887790f411dae3f287ed0ed61ddc3bf88431ef120fe3cd80b08ee302c43cb879b0ed61dc43bf883f1ef33de40344fa58162108c3cd8fa3919e20fa7d0c7e51f393e7e3f6888710853e7610682329f370f6c2114f998542116c04c4f97834607f27cac1511ee13e4e02980d104e6054405887970f361dac3b8877f0f623e46032800502593e3e04082ff0f1a3e3646f88029f1707541e74f89808a01ca7c3cf8101613df67be80b09f0b233c3d84f8381aa3cca7c0c7b11eff233c3cd4f7d8f3a3bcc0964f7b8eee20227bcc00908453dde0d188be9eeb23743d6476f80a61dba7b9c0530066033c0a58f7180ca3cbe0588f2f0efd3dbe45987be9edb0bc41e74f6b86760f2a7a3cf470fc93da60c481fc9ecf07140964f658062056c0324f6391ba1f927b0c05900e53d7e46f87ba9e5b02cc796483b91ba20ea7aec0b10f763d6e46f87989eb30bac1e74f419e821e7a7abc05504b608c40f887e511ba1f3a7aacf2f0f9d1dbe07780b10f2e1e643cd876b0ede1dc43e787bb0f6207cc0bb858b025d3d4e07a813a9ea31f4c7a7c7710f0601b27a6c7b311661faa7a5c12d00ca3d263d68f4791ba1dfa7a2c8df0f493c2e30b8f0a9e870cc401e82229e8308c479fc7770fd93cf617a83589e771fb405887770f3d3ce610682309e6f1dac40082fe9e6b03ec0c34f3385fe3cc605888011e5f23743cb48bf809202523bdc77b117d3cb605a83ce9e571c043ad8ebd9d7a1c9a794c0e100e50f3624d85b487970f3405e83ca8e5b1bec202858309cd153637d854d0e593c9e10a86ec8efb1df446d4f258aea07b42e3408b811611ea791c16f03313c863808eea866f1bf419b4f1f8b8e1bcc25b888f10ca135a78ec70d0eb93bae399875c901b1d04775880c918f231c3704f1b8f92219646b88649e331bdc38a872a9e2f21fc449882090f323c443c4f1581ca0c4a789c6f70e5121b6478886c9e23235c4064f0f8e2614e409585029e1b0bc414f4f0b8e661d6435c88ef11e222e2784c5c51e0f235446b888e8c031be4300874f09cd3c1628e851502013c0e2bf82008a570f9c2954f0181ea0472398c7630e613bfe3f288dd10013bf61d483949df7126c0f08ef98a3a16b2412c8dd10493bde05b80bf03fd3bd64208ef391661eca778c3a706693bbe37885ff1ddb1d0444d8eeb91ae239a774c0e11dcf074c0fe4ee58d821b2c1768ee3893e030a266c0f909993b8637386eb0a4d3b7e0eb85ac9dbb1c543974edb81ea047a103c57f08f5080610380b304013b6653783a915ed3b5e2ac87309dab1bdc3984ed3817a080a768c0e506313b3e41d8ecd91ba2152295c49508b1149629586e90a4916be37e86088b5716bc05f85aa9d97161c1d887549d93157c3a088791d8f23c44704ec584260a7a761c8d31133239444c47ff8e821ffc46088e88acf1cd42cf856709161d62760c62b1d693afe2b485609d7b234475dc8f111dd3ae607f81809d6f1314263802a9d6b084c17782509d6715a439a858b097a157a758ca2d0a6e28c2393c6ef0e4d) (ReplayFast.packedGroup 6 0x200c12d90bea18f032c153818d2181431607480f51eae430e861818d031632ba861ccc90326341a860c07907020a4c3fc88870f263d5c0028080a17f0b5c85650bd841a015416b80db008640d46c881c101aa0cfc12d8f390fca1fa446e88cf100242bc17f815902ca0a846808dad1ef2026421e81ad217319ec2395035841a01e402a82d707020a4c3fa88cf0fd20cfc81a505f8fea233c3f4805505ae417a856c0d505fd42ae14687f9110e1e4c7b48080a0ab0624774502f80b6074c09d801b01d2083416b8ee903123d5c02d8f2904a6083403c805505ae0cfc79c87e9119e1fd47f6c28d054636527abc079038e0e0485681748f5b0b5c7088d9900f2071c1c087ad1b7a03547ab8cd3054e063414787f9110e1e4c3e090b89eaf03541c081c705ae036c7ab82a11ef206243dd81f503e205940ac8e2d1a2203d4715900d1f1b16f471747bb80f21f543e888b311be1fdc3dd90549eaf0b5c1c080d501b6071c03c805b051e1fcc46f87d11006209c17f902f04a60d847c481f1031634423dfcf8d0fe51eb602d81d3027603a43d647b19fda0a3a3d6cee900f206240ba87bf11661fdc3d84147828e1eb470d8e4f1b4238f46b482d5038a08343d98dc901aa42ac66e818d068605347ab50ab9b421ecc6e480d5041a071403b82d501b60d0c12d814d1eae42ac85e5087a10e39da85ec20d05aa0a343f988df10060c0c73b90bb8d6e39c23d9c20d01de071403b82d500aa1ecc66e82a7051a1fd446787e9068640d2843c6171ccd1ece10682d500aa0d0c12d8f390fd622cc3f487b3119e04b43fa8149051a346c842c2a11fad1eb63d68d9d1c2638ec6b18fa180ee071c1c082e1041a0d1c84347ad9e063e848428d9b1aba335406587aca16b3fd40f847ad868e071c03b805505ae096c3d681551c8e10ec7258e451c86120430b8f7ea10b0b5c03c820d216a421469d50b9810200140ba50b5841a01e402a82d7068e42e41a3820d00f2015416b8381216a0a4a85cccc3054e0a3485ad0b50fe93e8616b8e111b32355c6698079038e0e0402980ef054e0a3c3f987f911be221c3cc87c102ea06240c68dbd01c207f40eb8e2f211638aa781cfa10fda366c6ae87ad1e0605346df4f038086036c0a481551a2a391c0d18fd7087a025c78190b78d1211ca3d6c3471ffa1eb43d988dd1166200440987eb00aa0b5c12d8375046e3ddc84ec0d91c893dde18286411c951fb616b909d1a76072c1a38f770fda42dc06a8d909eef083403c80550086036c02c807304a63ce43f488cf0fea0a34150814d02923ddc6c850b7868e072c106805505ae1fb46c890af216b233c3f49034a15f01e406d87d30fea07c414690ab83120a847bc47ed841a01e402a80db04b63ce43f687e9110e233c3da87f5025a0a3407582a11eef3ddc680509d841a01e416b908587020a4c3fa88cf0fd2015416b909f206b096c79c4ffd838e01541a38ffc9f4336647d080d91c553e866ab80ef1c220e0416b8fa10312427c8054fa18086016406d807304a60b5c7bc901b05423cda0a3c14721563682036c0d100d910d602a806d086a1dfc30588dd1f413d2e03b90ae828f42747a58e131c2231a46cc8d57213e051a80dc0790f630a4c0ffc20b1bed051e07781c701a201441c0807905ae051c0bd81750312406c71787b1029636f406e81fe8f63071c02882d71ffa42143d841ff82a607fc716501b8b363f0409a859f0f6a20b41e1459b8b3a166c80d83c2828f014403c87bd0f7e233c45987b10fee3ff4147814b028e0a846de8fd71a213d2e84e909f05c2015481a8c4d1b3a366c69d80d104ba01e410681cb20523ce47a58d910fd2051c4678d010fea3f5c150828ca06b0b8403b81c7206a0e04106908785261fcc46f9086a06b40d471d41ff83ae172c0ff50b38b960802858c05f086940d617081c71aba31bc12e9034a15f05ec856c2931fe73fcc3df509da13a42ac0e3909f215a384c7088c691aae0b5c13980d102a240bc7c8882d910e20b2856c1c705c242848568c751ac633640a880c71e9542b617081c721463574637903581a240d2851c2e100aa071c81790a31e71428612d90a0a157386c7278c7b1ad20b54068825d02a242a60e290a786863d2a852c2e1038e0e0479c83c321471fa44678828a143098463a509f867e0d046ab509d9b3236846268d9d1a760b8412e834701a205440e58f4a950b1654542484f905e213a84dc8dd0f713fa600b8fe90fd942660718f60a12f0dac4bb509583a6030a849c49f20c94246174831a9f9f3f3c149508f82ca07da846d05d040941a602a9068a117036424180b08f3b1e740585089867e40ba843c827205d405602a9014a10b233c414902e9f4f3e9c0425083887a11ca840c49d018541fe2a78204a0fb038c061507b80a202c402887970f362374467877f0f62019409682530676092a83cc0791f8141de41d877e8ef3014403d87791f3541d627885b4a0e73fd40fb4f7f9efe02c2838c2db1e7141be2bd8ec6a0db20f4424c8df109141ae17380c2a0d30cfc11c506780a202c43cb88dd0efe01a40038f3a9f0302c47c0812ea0cb017417480c2a0c701b47e281f6a0af071c03b9056a0c316dc255505f867e3ce282ec5b70961416e15082fea0b30d1c7a5505781de0d1c7e05055852600440ba505386760f4a828c02f0109)) (q (ReplayFast.packedGroup 6 0x164794454d8e2e1532398c6f70e611e5e37b8edc8c071be430143398dfa0ce23c1c05d1d81092e02e824a84a30174128424d80ba0932127c05d049d13a637d84e88277016c09d414180b605020a1c05b028504fe02d813e827b016c09e46098df21822302c6f90c09181e37c860689df1bec27744eb8df613aa273c6fb09cd13b637d84ec866b1bf419a472b8dee1caa397c6f70e5d0efe37e8ef086fb017475a42a98346416a0d8c2751c61057602c847d01860be4058ce33090a38aa039c1470362386c7278da11c7a0b5403b820d02ba372406a807319ba0a9c12d834880e7393c0ae8dc91b4206f471e807700e631ec0ab8d1b01ea097416a805500b604ec09f81e11cea0aa415088bf0312058406a806d0efe1e0c46e88cf0f2e1f4c05881f3091a16ec1be42a9841a0b5402a828d0fe6237c3cc82a882af06f40ab40739c9e05746e480d51b4206f403b82d500aa0efc68d818b00e6078473a82a90f2e23743e7815903e101ce0ae83bf0086016c06d807304a604ec0a08dc91c7a393c3d88da1037a083403b82d500aa0a347d687f311be1e641548e751e0a421a1dfc04300b6036c03982531c9e372406a8da1037a38f403b82d500aa03d409d813f03c239d4404818905521e5c3cd88dd119e1f3c3f48f9d03ea39dc2dd861706fb39cc2888e668553422c738415d9c7a08346d080771c9e0b547a98d1b02ba337406582a7006e064c7f7415d9ea6346c6d083bf18f6393c06881d31c7a083403b82d500b6050482d81890552072473a850d1ce605747de877f11ba1fc43d8828c855300c412e80d100ee0b5402a82a902ba39cc288850d1cce200c73a42a98062097406880ed041a01dc16a80551846307c7de877f0f02237446f87690f721f943f887a5002e05d40bb8f9d1e720a3408785db097e0e0c1be8711055215ac76343bf80ee38f472783bf1d4b036473843bf80b6010c79483bf0f630a8c70343bf84a6083416a83499e6e0a320d8c14703620efc7a782d706921ec46cc8c4d1986366c6c8825d00ea0a9c106828d0f7e42fa3d8c1c70f6201547528c6f19aa36fc068825d005e06340b09001a0020192752c07705ae0e0410682931d4a097482f4ea585ae31648638c308f6301dc16b8e1118d236f4669838101a2063401782a70f610d268278d9b19aa38446378f531a2a074c02d814106921e361048dfa869309740688055038e01dc01882d7069205747528e468693064c12e80d100aa071c03b803101da0b5c7de877f0f02237446f87690f721f943c687a5002e05d40bb80830102043c25f837f06f615ac33a8348a09f3d4c16b807920c634046cc8c4d198600c410680d104ba0a9c827828ca0c701e47a982d7038e0e04831820d05261fd446790c8a17b30e40c98c30a0c701e46698d11054e03b40c9828f1fe605d27a9c1d31ea3016c7a943bf83620efc7a7cd9d1c261fe671d807707020b8410687f8877f06c40a383bf1b36384463781c700aa09747a78dbf02ae3d4468a4fed8b86418a7b2c5eb00553d4607a805b027605840f08e4901a23d440fb85bd1c893d460688f5082af03440ab818b20023ef27a7ce1103a6016c09d80f51a2a00c40a0825d00aa071c03b82d71e9e391c0ae833f12e13d3e0688ea58a2214347218e491007123481b434980aa306460a8017046208cc2ed83491d8d0efe0d881471fda0efa3fcc2930fea233c85e47c180a23d3c3fa43bfa1960efc6268d91067e05844b847ad83820974068805500f20b5c0ab8fbd0efe1e0c46e88cf0f2e1f4c40280b103ee0c14347c4a51b550efe106805500f20b5c02d81c707020a4c3fa87f30ff2233c46f88870fd21e6440188270f821eb434780f5027607847b280d104ba02c47ce860b017e02f40e382d7077e0bfc182869305421ab445f86ab03123a942cf81789ecb07840e382d7191e422c64547ad85ae01e4106838105261fd4467878300aa03b47ab818b18b2034412e8f648d1f0b5c03c820d07020a4c3f988df10061e643fa88cf0fd2071c02a805b1872034412e80b11f3a0c1423e860b0d5a1a3c69586ab016a02f43d6813aa19701e416b805b18d236646de80d1038e0e048658d1101ea04ec09f81e11c5e4334867c8df0fe6406a866c0510f321f4441380b1077e12342cb8e2503ee14440b18e2ca197055c0c590478f7607c27f6c1b1028e3fb482350c985ae42f63f48055067e428479c508981a23ef27f6c20d03a601e416b805b027603a407a9089189a3404068825d00623fb4827c055209d422606e8f691ead411e0d8814718d236640e9805b027603d46888273006203a41c081c701a2014403c905b031205d482387bca0b703740fe47ad81d2006c1c0807905ae0a4c7ab87f30312237c04a880320b506c60d88d9d0f5a384a817c05b03a604ea3d6ce3b05c21e7e03b820d07020a4c3f988df104e071c84441b1828e1eb48178d9b0f3e42f20d7c1b10ea606ba85ecdbf067e016c4b8815902ca345472380f5201a04fc7228e490a9e16f456b4f7989063912404c04301b63de404b811d075a1a2416347298aa61ca23cfc1c700ee016c0e9813b00363ca4129814100aa0b5c725833f1c8a036435b8305100a202446788870fd21e7c11b908b0c2e392481ac51d1c851ca638b8728a05f0b5c03c820d205e42f481a8cc31b220a9c14687f311be) (ReplayFast.packedGroup 6 0x39223fec0cb05aa00e410482b304621f9c7dd90550101124e2b683050782128c2cf88af0925051e79c82d500da01cc19d820d028e330c15387fd0519051e10682d5028e1ff63fa8fc704b608c23fccfc70fc9051e149828d07020a9c66e406d9e72051c0368e4f0ff2367215cc14b0f7101b60a38f3900e601b46cd8e3d18de071c15c8dbf02ae34540b0833b11ba357471e80d104ba0b543fe8231000e1fc403281890f0e22fc7bd82a1217d1ff619d88dd1aba38f4068825d0fd63d8c3ea880103e242fc0c482a1117d0ae61a981d306760aa468a88270422083c104905b0312056c01880ed01a2097471e81c705aa01f4844877f0f021e1c84d8f631e8a3dec0ba8177046e043c1bd84b91e6e1ff418282ff0cde0ae279bcc1518321dd430a8e4a904f074c1548d150062034412e82d504621eb679f878700d1165e84482a91a2901b679c814700e60cec79b859718f6372412e87e51e7e1e1c0b0806c8b2f083416a833b0b2e097462683810fd20a4c7d588268b2f083403c82d500aa0cec3f287e70fd63cfc7d587d510560a4c1468381054231346c880d10f5a23740e08d01078234ec7ee80f5117e06240f881f502c6165c6d6900d1b5d22fe07a88bf1eef04f47abc71f06a93cde10682d506763d5c63d825d0fca1f9c79f8fab0f0e0a341508fd71e6e346a7abc33b2142083416a87e50fce3cfc7d5878705260a341c082a1189a3f5c6808f3782b642220a3cf3900e60cec0a387b39c9e367471d82dd0702071c106868f9e6e0a4a0a3c7b31e7201cc19d81470d1e36fc12d8f569ee708dc7bb83749eaf366c03b80d5037a0b5402a8f0305423f4c0c48e4b1c8a01dc06a81bd0d6e0c14400880711261f547bc848103ea392472185b71df5129606a82d500aa08c43f58f3f1ec61f547ee880103ea239c2528e449e070b5402a8f3305fe11f47bc88051c923f1c0f082370c16392c30b8e430a3a42c4013813c8d1f0b5402a8079041a3c0c6d08d910382035412d83490fca0a843f58f3f1ec63f4c3ea8fdd100206240fa868f11cd3c0e12d8f029e9f03b44764f03841a0b543f287e71ec63eac40082930702372406a82d51e9d1ece0218f3900e60cec3d98e4f1b3a38ec16e8381041a0a4c3fa8fc70462094c3cc47b39e7201cc19d87b31b3638f4781909d1ead3d9e7cf84229eaf074c1548d1500861e6412981c700ee0b5402a8e4b1c8a3cee35b8305100a200440a88931e7612047238ea58876390a3d9cf3905aa010c039833b041a1ecc77487990346094c3f287e70fd61fbc7d58817108a0a4c75283811a0236c479d8dad087610f46d48da71b560f5c30b848108453a9616a82530fca3d8c4008ea51e9f39dc85d83049e77057c3f6c72506e91ece79c87ed1ad21ecc6d04f399b32386c0e38e1105ba0e04039833b0776433c4134f378fee20ac1dd4f2b9f8601a2036c05100d93ca602e907a9e3b1244810459b839e166a3b7c1c90edd3bc60288fec86930b4c1a44edd85ba430203ac0751f1d3b5e03a8fa69d83015479d4ebf80aa3dfa75ac7331f691de624387788ed7015c3b548f1837e3dca476c2dd1ead23ae02a90a4851701e414548e98906408a473c2d706092396170905691c7015c7e548e18e663eca46fc1bf208123760df902891af120482548cf80ea4142466c2db1f5923263998f2a918f1ccc78e48c18dee3b5a034c05100d10196028806480d7014403545638e6a158a2afc7350abd17f637885fc82eb01dc0ba423180aa08c2042c07501090a4603c8290851b01e4146417780ee05da0bdc07702f5109602b84248847015c211408180ea0202226c07b0899108602b84208853015c214442780ae109a0bcc07702f108d602a82348473015411c423380aa08ca11bc055046d04d60298134825f014c097413180a604c2099c053026504b6029812c889701ec225444f80f6113a041c0750105021e03a808686671bd419944db8de6136a26cc6f309b1135e37984d6852701e4149445180f611423acc7330eb10e1639b83848acb1cd42b245618e6a158245bc7351d7d0e2639b8388870f1cdc1c344d58de613523adc7330eb51d7e399875e851f01e414745ff8de217fa2fcc6f10bf117ee37885fa8e531bdc39448b580b63e22459c8d7118d229646b88a490e3235c438489b91ae226a457c8e51191214647288508f8f23943e348a9919e22a240ac8cf10291f7e46787de8f4f233c3d3489391ba40ea3b4c8dd0ed1211e46e88ae9063237442348239062208a408c83110211f3641887cc9123224c448487f912621fa434c89310d11f2e44987ca87bb23041ee48a79182229a44ec8c111391dd64788774914323c4450482f905e22da456c82f11592226417888890ef20bc43b485f905e217a443c887116922ae44388aa9033221c40c47e3910e1f8a441c8b3110521d64598874902f22cc40b47d591661f523b6c8df0ed920de46f88368fbb237c3ee474191da1d02465c8eb0e8123264718740918723843a0485391d21d02419c8e70e811b8646686e09013232c37047f391921b823bac8c30dc1124e429849287bb20cc1ee40178eea005a3b9c773002d1db63b680168ed31da400b47f1819e014480047e98702071c16e83ba8fcb015483847b981de014c7b347b181b6010c7b047a580ba3f9a3cdc7351ff51d76399875c8f33))) (q (q (ReplayFast.packedGroup 6 0x15403c816702a233a465e8f5301ea0cec80687e519d63cbe7e38f2ea113083416990c1054e42247e6828ca1131dfc068802f00d135ce068820d05a635cc81c877f1ec63f34118828d06760a9c7a9908a9ae707541698d7320431dfc7f3c20d218d35ce068908900ca00bc6574ce58f260b240d8806d1fce0754068820d00aa0b4c03c90ab1ae6059c0a88ce9197a3d4c07a833b027a40343f2851119d63cfc8108ce49ae708340ea90ab01a2422c6b98f529fcf01b40ea8793059206c410690ab195e3f9c19d87e51e7e1e1c86090889fcf1e4c7f350ab81a20b4c03c82a7005e42aa860c15b195d3f9e03681d5040a3f9c0fe4793859203440d882d300da1e4c86090c980f2056c683805502ce05446ef8d4503be03d409d813d201a0cec2888de10fca376c0e48f3f201543063c990c10591431e7b18fcd1f9708c47e58292a18341046da4d73867635cc3f250bf89e242ee30590b09fe705d47f982928f270b240d8806d03aa03743c98f9702b6034479b8d0e9ae73cfc3c390388f27410406e81d5041a0b4c15487931ae6343c15090890efe3d8c118833b0276006c04c867b1d4a198a820c0d105a60a8c79d4d7381a208341698f3b051a343c3fa8fc321110b260d8820d00f201b41648d7319920a9c06583489ae735cc06c80cb19cd35ce10680791ae641046184d73a09e0b4c6b982a719da1adc85d504f841a01e46739041854e0d22164c2c9036201b48208c59209e03646ee504f9bc6036c0218059041a0b4c6ee86b71f7e0a847e9809908b6420c85e8d4501ea077c09d833b0fca1fbc42f84ad08fa121482750bd80aa01e40e2834302aa1f946ef8f3f08763f742408ddaa107161c68381b302be1d448418dde9d3b1fe43fa4e9b9d36185c3088e8d20c63a72820c06d03aa3fec1549040a0970be4061847d093e3f740e48c8e83ff083402a807920963484076814902be36140ff8d81007e10ec6bc861707ae42967f48fa89a43015403c8cfb038a0d0c0aa87e51a4e3cfc21d8fdd09023482843c61709023b02825cd25029235fa164c2c901b2032c8258ce6a0e3185c82fc3d70845412e1648ffb01b2322a814cfef1afd1e4e7f78d4f094a33ea164c1b1041a0b4c036904b05923324153828d0fea40447e3879304620cec8148fef1a8a077c7a850299992430c8148d068593083402a82d300f20b2461882a7119a0a3430587f520223e147e3879304620cec82f8f53188e0714077812f1fba13c420f847d191242c41ea83df002e00ec641505f986242f48148c388593075416980e120be0b24153908b19da03d4838813d0fd613c443a82050b6e153c67487250a8d0b2610682d3051a3efc3fa8fc704620cec7a982c8a0bf03841699087214a0a9c676905f217740cc838c0e100b2075483850a5841a0b4c14687f51f8e415c19d8230a1173fbc65e508781c241ee0ea81fca0e33ea4308861719de3394831c2f92101417e35b8ce6a0af07541028fe78b0206dc3a883ab1fce198a828c0791e6e0d241538ccea05300dc04042c99fde40a2162c2c90ea20b12825c1b100da412c82a8c5920a23f4c0d58db5041a0b4c151828d0fea3f1c118833b0f5941560ea82a89f7f0b4c7df828ca0a3083403c82a10691413e06182f91bc941367f78d44a0973fec820cc39094a318a81dceed0bf940a66c286b71afd40860e4900b891a3f72800c617084d3fee13f87b09fdf0d0c7f6c7e51e9a1ee27f5c2f901853f9e17c83c89ae7083403c834883ff360421e8d72836306c40ff4fcb86760ddc1e44fbd83e21f4c7e190389f6b06f40c580310fe13cee1058033051a413403241ff83fe3cea7d9c48111253eb633e82ca9eff00e410580811fd60a3279dcdbd01aa3cdc6fb4f39854206247e9415d82ba078c71784831c553cde03c82a31e7507fe1698f3719a60a9c0658f7f1e72094c0a38d11032600dc040878b1f9a07fc1464f7f99a63dfc6fb4fa7805e05447858f9d86760f427c7cf4900c93e2682680689eff032c15380791e77082c1a44f3783623cda79cc27318d13cde79b806c87c70f941f186ec9e6f07541548d11094a37da797c1c9090620fa785c0651e921ee2752c2f907a11ece3b08ed48f5b0e541e544a585a60a8c251c03d0927082c198828d044601ce3ef87f480db01cc19d8f3900da1eca0a3c0e1008a3d8203ac1931e9d01b60368f3900e60cec24981471b3638f466a8dbf038e063412d807518de00bc0b087f080eb33546df8d9b031a032c0e38077182a306425184a5031a096c06582d5000e01d415b801120160dec0e38077046e3afc3f387eb1ec63eec7af87d51002020c0bb81f503e2239c2b6858d094e05942cfc8cb11221712252c25b094a05947238e4b0c2e3a92252c1f10fa61f5c40a8f7b1c960dd432088e68947096c25244939e72096c0398f39028e366c0368cd506a6032c19d8f3718de00bc3d68e3d19aa0d4c63781d305aa0cec11882370022167c25180cb038e01dc16a805502b6124c79790888b3f074c0c984a39a2a03d47bb4493805e032c16a8075056a0adc0e38c15183201a43bf87810f0e426c4128fbb1ef605dc1e08083060a1c24349859f0926128c7854f3783a6032c6cd8e3d038e01dc16a80551c9622fc7218e4f8c2e3afc2408e44917f391479d86b71a2a0c1407a8801027a224c28e88279ef2) (ReplayFast.packedGroup 6 0x83403b82db02ae33641c282b5015a072472c8e5b094a0cec3f287e70fde3cfc7dd8f451f562114456829302d605c42cb8d1701ea04f4278851d2002394a2cbc055006e005c087808307aa133c22d83f31ca210f421c84171cae394c2f787250c2e1942252ce5b01c2075402c8e130282147c286851d0ffa3fac72b872f0c6e1c944e24385808a345c700834983263dfa164c4810906394c28e8e58856b03840ea8059041a01dc16d82a79cb63fac0d88ec082af032c71d8e131b3a01b40ea82a920b6345c0c480ed02ae0cec3f287e71e8a3804107c03d021b0cc408641b1a02639520abc1d5054d032e03681b100aa0b540658d9b00ee096c0ab820f18de03440b0816702a2056c6df8e471aba34540ea82a901ea335409e900d005e14447248e430392200a107c25b1b3601dc16a820f1b7e03540de815902ca053468a8e471aba03d40ef813d02764034288833b1c92390c2468f991d7d083e84e80e103aa096c6cd82d5041e0ad405681c9038a39246ae82c91c96391435b82050b6e172c2588e4710b2057c7e38d15046e03d430b903502790ad666a81d504b6366c03b82d500aa0ad46ae82c91c960d2445f8e428693366c03b8e4e859303840ea833b1ea6050468a815f20fe391a15ac07705aa01540aa8e47087a3904725843b1c8a390c23590c6841f03840ea825b05aa010c15482c91a2a057c723843b1c9639147218f890c2e129411b41578362032c6cd806d041e36fc15a815718dd0ade017818d0fe1055e02a82d500ee096c06a81bd215235740ab8d151c8a03d47788e47201a39242419018856b36fc6cd81bd01aa096c16a83b30b2e42ac6ae81df069206340f887d30fae3f1c40a8f7b1ee6366c6df80d505aa096c2cb90ab1aba06f40c681f10fa61e9c3e88fbb1ebe1f5c7bd82ff056e0ad419d833d1b3636fc0c681bd01aa305460c813b01d203d40ba8d15070a00dc4118083021e15dc3a043498692335402180db05aa096c2cb90ab1aba077c0de80d500ee3c0c1508095031207c43e98fc70dc208da1a4ccd505aa096c2cb90ab1aba035402a833b01b6077c0de8077027603d468a818b03e21f3c1a488928b2f06f406a87b51eea3dec3e782ff03e20a840c4818d1fa63352107c0cb213a01b40ea81b10196366c10785970f1a33527ecc2331f7b00542114c17893e3a323c6c25b18de00bc032877f1ec60b548548d5d182e1e341184f998c2e392a60bcc6f005e01943c08f45067604ec7a980e91a2a064c60b4597819606c46cd820f0b2e01b279bc2d50c221ac434b4ee387ba1fca2cbc1d518de165c154905b0f0234540c48f4501da00c460bc10d066237ea3fec2f91dc5084603b8055005a012402580651a2a37ec720878101da08241988f450fba1db408883f5044d083e03681b10196366c10781c9038a39241088d5c8f5b3e7c213421181c2075412d82d51c96084419d86e1046e3d8c40083050d6e3912108ce4b01c2075460b902f028203f4286851f0dda391c39786e10e4a17944e2420f81c2032c107806d03aa06c412d8d9b00ee0b5472282110f5a3d4c19d86e11f123afa370c6e11c951eb603b82d500aa35741a187b91de63e243ce46158cee1992108ccd504b6366c1d98d15042218546ae46e180b2184430b8e4d20c6390a30acd9b19aa34540c980e11bf60b1415987fd12620cec82b4211806e064c076825b182a306416a83430f721ebc3da8fbb1e8a3d7c79f8081021a043c0bb8175046208dc72582b5065612e41c282110c2a1b82107c0e100da07540d880cb04b6366c16a80430592083c056905b034e392c1ca8e45094a08dc3088fd91c9912967b188010fde217c35b83031f3212b2107c1d50552345407680e100ee305460c8055076612941188237000e084410787ad200e3d147af905b0312392c0bb8175021a043c30a839b070a12e437047ad80b211f406182f91c9a184472544a581c23cfc7ee83499f123912164c1d506760a9e82d81a70f59032e0d8820d05920a9c065807904b60d22164c1b10592096c25280d51e6e36523fcc7f506861fe2252c2c9198636440d8806d03aa0aa412d8d01094a3652164c1b105923ef412d820d01aa41427dec2c9036201b47fd90cf02c209740de80d5041a01e4820834905423ef405a80b3204240e27dec04904ba035404a81891f793f162e190391f8a07ca810c2d52041410612e904102ae343a867c0d504b63cdc63150cd902e1faa865cc8f0906322a863c6b709024122860cf8521570d0c3dc4f7f85563dfa0d8cd990362384205dc031019e06f403b82db00ca1dfc05d80b51fcd404e809848100be394a05dc0d305b60154032877f1fce224c05d90129f133e24240805f1c85422644987a10efe2114034800908413fd62dd84f503e63fd409750138906404c0f18e58a09f13f409a501388fa121406182f91cb93fae30886171cba418c7294f8989063e240f18e489f1311f424280c305f23932370c8230dc13a3617c86aa9ae7120c2468d7f1d1a053c21d8e989a57164c2c6812f202605da675c47d1a4a120c2428d291a56078c7f542c98362096c1644ce587be42c23c9c2a101310b260d8820d05a601b416480d10f26339466482a7005e0a343fa8fc321920192672c793059206c40368ce5016a034410682d31ae642248278ceb054e00bc7c4828c99d7)) (q (ReplayFast.packedGroup 6 0x6240c68dbd0177039483d40b1800231a40258cd3018e00bc7088d991c3602c4086877f204d02c66cc8e11000231a40258cd3018e00bc01f9027031a36f407281891c36071c1c082dd018e014403b877f0f123f34449885f051e0a8403f80b106321ab47158483096638bc2db81d7040502c617680b080970004634804b04da37da025c03f01be00046348d991c22012c6de80cf0176044470d82eb0f2200cc6fb4791819e06f4028807700ca1dfc3c28fc31eea426c3ea81f30f22355c07788df057205d40bb858b06760ddc71781e307911e4602d81df018611f441f82df1c661ff47c68e2a8523160c3aa4111821a1dfc0328005000e23b2086c38105ba426c7e6877300220a4a05dc0cf01be06240c58d111bee01241058033012a0194150877f1e763dd47e682d105ba0a4470d8377079e077c6ab8f6b0571012e01f80df000231a47088d99022202ec70d82eb1bee00cc086809f0096068c688849305420a04189404b8066082c028806b0efe012c7e68d11210a0a32086c0650f023d1483d81a31a2203b408647738702071c0ba4111807e037c0008e111b32062405d907b1c35012e3c087dd1e8a1dfc03b80ed06621da4111822702220a841fa804a817731a46fb803305ba0e0480d87f51f8601aa025c0950096388a000c001017637da252c395079d0e1616e83810709057612987b082af010c3cc40bb84de38c2000ce11017600046de8cd3019236640c681bd1bee082c01c82ab1c6202043c787910fbe1f5411281f30bea388c21e8156800300fc6cc80bb000236f20abce2b0b8638b2054c1e30ff90006164800080e7082c1468073044900060718df71c22055c70d815d041638c42528d11037a01dc00080a905be38cc4b78189117e078c0ef8e2f1aae03bc7fa8e2d087610f47158e251c4616f402083d703e61f543b948bf9bee082c071804302ba01643fe8e2f1c5616f40f987d10fb23eac42f84ab08b6026415088bf052125be02180e31fa6025c16082c3120f241c2c1890b880a11ca483c335024912a635585e50cc9000607180431bee38440ab8e1b02ba082c3d88e31094a344417581bd00ee00047e98099031206ac2548d5703be03d409e833502461eae2a584c30e5912a60de807700a603bc3b7879d1fe638bc779837703c6414c3dc400184160a84161830f051a1fd47d587df200e000448582250c7619942f28906894b010c076818b007a0cc410787a90f561f8c42f8223044e0a842fa80991c46116c21e8e2d1c56035c2e184aa82af0b741c0815719a6063406483848727427c3f44385837a411a0abc04307020b740de8df7041601b41498d110fee1f5441587e90676427c07a813b027e078471781570593035c71542a987ae10820abc1f103ee06242dd811f0a9638b205dc03f1c2202ec0ab82a919a500de01b8384856b1a8406142a983aa0bac07181fd1bee062415480cd1c550aa61558039041602043c58fcd10060a42153c4f10279055e0ea82eb02ae36620d8c8031fe5055e02c80e3018611f402181fd040a37dc0c481a30b6e082c6888e2b01da0cc401e820f0f521eac3f1885f04460a8404c831908b61ab425440bb9c22366470d80bb19a637dc065c1c707020b7403b820b00720aac14987f51f561f7c1128e310bea388c21c8e251c56015c0668481200d02ee7088d991c360e0401f8df700da34447eb81a305823ba41c98353213e25ba036c20b05ba03b401e88ed1e72124a01fc06d0196384c6ce8e3b00aa0b6c03b80bb007e31d4850816102ce05440ad8dc11cae358c68b81d505523d4c07a8cd90676403409e80c70fca39642888f3f0392402c729403f9c260ad47098157007e30546e0403f807e12920abce131c76083403b82db02ae37040de815902ca053468b8e571ac603d480681df027a39642888e5b1ca6185c2468ec082af384c0ea80e1054e358c0d882c91ca6384c72a805900ee0b6c0ab81c91cb21ff472d8e5d0c2e1abc60ccfa90f1b1a5c41787ee82af016410682db02ad0b2603b82db00aa10ec72b815f1a2e3d4c07a833b027a1f9428e8f3f1cb207247ee42a780ee0b6c02a81c502aa0d0c72b87e508763cfc72a90091ca5055e3c68e5a807f055c6b181df01b6016471d820d00ee0b6c02a82a91a2e03b40af8e57087a10ec7288e5b1ca60f5c01f8feb2149055e0a681491b82415468b40bb8196367471d8e1300da055c63a90a11fde358c1538dc1019e06f40ef807705b6015481c877f1ec6224c3f2833b1caa02ec1648d1701ea050a153c2a71c750d167b18fa8854f0a9c0698e54867b00c403542a79fde358c0ef805b041a01dc16d8055183a306c81c877f0f023d8c7dd8f450fca3ea419d8345067a3d4c68b80ed00621da42ed82a719b2064c087808309760fcc3f983dd0c2e396a153c0dd1fd6396a0abc0cb1c260ad406581571b8238ec03682a7182b035c72a478d9fd63b02153ce131b3a3fbc6b181df1b8206f403b82a719b2063416d820d1cb61e3472986171f523b043f3848f1f56397414988bf85f2200e1bb83ce8f1b10ec21c8e551cae39442e1846b007607cc04185979f761f42153ce131fde358c0ef81bd00b2083403b82db01b60a9a0abc0cb1c26055c15ac2631cb5055e06582b502ae129666c80cd1ca90e161558492856b032c71d8e131b3a3fbc6b1806d03aa) (q (ReplayFast.packedGroup 6 0xb6c106807900aa20fc7ee8fc720223f2a3f0c1d505d60b6c83d81890f1632f40d18cfb1a9e03b412a87d1841e1eee7f387a28f17075417582db041a07140778ff306ee0f2419d8fed0f72094c1c2c7af06263eac150828c832b016403c8fd3021b030c150847d1fa1012e00082db041a01e402a803f0096038c06f80e5189a31ec62c8c310512322c1c0818d0f763fcc149810d03e600147d5878b200e1284041404b8002012c6d08c4d070a36440e08c131986307469d8195067e07c43e887d2832b08340c481951a02011407a88b504a604746ca8327067e00e4155822306de205c3f04c1d868e304c6618c1b9b2a0b6c10682ab051a1fd47e387e504b236c2609c3851b22070416d820d067e42bc3e8cfc70fa10e1616d8385031230446618f7f1b2930460c480430346340419f8c111a76074c3cc82531b2a1f946d883310fce1fac7a28817041e0dcc0748725027a08142a78dac98230cfc0d18d01039630421c2c2db041a0f0c6618d9505560e12608c0eb025a1ed479f87d18fca1a4e1318db087870b6c1068fd31b2a0a841c2c255051a0cfc74e404b800200fc02583c30cc60b6c7bf8e0705b63dfc1c28db48cc701f416d820d031206348618c591b9201141c082930fea3e143ef8ffd1a8a431445a811d04a636d419380390556088a1e1c2db041a01e402a828f0cc631ec1c081c700ea3b7480a829318720a8462387f50fee3eac7a98fc71056401c19d823907861f94349825319260bb4189466385b63dfc70382db041a0e044768075202a0a4c07487f51f8e05e4817833b1a1e1f941298146851f0b6c10681890326069463d838105261fd47c28ffd1dce311a0d2c1a51a36051c1298fef1dd235a20d2c2db041a0e0414987f51f0a3f1c7fe8ee902f333ec0a3825301e7427c3f2404b80020b6c106807900aa00fc079804b0512069463d8c59070240543dd8293188e07cc3fb8fab00b616dc7b7900702f211f42c68c8f03c23bec0618c8905da123c64941a5834a33741c28cc8834b0164144800105b6083403c8055007e010c0d28dc9051e198c45a80f504a61f44608828d05423f4c04c81ad18261fbc79f885f1fba11f4061831903c21ab473a88e91ce1304e73b82db1f52185c73384392171304602c82db00f201547d5900708fa304406147d1817a04f47ab813a8cc70a240d2828f1b920b6c03c80551a3603b47038e71041e1e8c7a288930fa2120c240866303e50d1616d83448cc716dc73a8efb1ccd0a3e0d28c1b1ad1069616d820d070223b480a829301da1fd47e381a518260e1468341a5870a3512025c0f3000208340258c7b186223b480a80ed188e30e40e98f96809703cc00082db041a012c66e838111da405414980e901da32f43fa902f195e22d47e3833b0349012e02c80f300020b6c106807900aa00fc021804b051e068c1588d1b0f4e1fd414682a1013230746b481d3018611f441f81c91cea19ec24f8662983b3fbc1298312809700fc02180f300020b6c176804b03460ac473c8d1b01da1e641a2c2531c0e39dc1078611068a1e8a60dcfef182b098c73b47a781da1e9c3c8c20f1c0d0ac616d820d07020a4c3fa8fc70f221e620d2c2530fc903ce00082db041a01e402a80f305620a240d28c7b07020a4c3fa8fab1f0a401c7fe847d188e016c06181e12195069616d820d034a3374861838105261fd47c28fc71ffa32f4609c7911169069602c828903120b6c106807900aa3f4c150828d0fea3eac7c2900708fa030c0d281751823078473a84831ce1069602c847d0186083416d81891fa60a8414687f51f8e3e140d247fb841a0b6c146868f8fea3f1c3c841a59ffa1a3c0f08791034a22d42418d29031637823c8c25309491a3e6a78d8504b2129619f87e4856303cc0c4800105b6083403c8055051e31ec1c081c705261fd47d58f85200e3ff423e8c47055f016c84a428f80020b6c106828f19ba0e0414987f51f0a3ff47748cbc851f0b6c1068fd305420a343fa8f851f8e3ba40ba8ffd213e353c12a87e482eb42ac6b440f38312000401f82ed009603cc6188175016103ce17682db041a015414780f319cd0a3e176818902ea3f4a144c1c7037a37220d2ce711bba3ff40c58d7f116a3492058c1891fa6025462c8049031630e2025c2db041a015405e8203007e0bb403c804b01e6069463d80b1192506962db82ed1fa6010c15082c3012e0a3422d857f0ff611cc42f8439095612142408e8e809700fc673804b02eb0b0c33141118702071c19f868e81e701e466e8cef01630e040e384851f9d012e6458fd319cd000601f8d991c220004634804b19a602c408881a51b7a0a3c0de80c7005e304c60890270efe1e043c2909b1f761f54040808303e60abc15882890ae605d40bc88c301e621e471585bd0abd0a3e01f8d99000231a40258cd3016206946de81bd0222031c017805100ee38ac813877f0f021e144498fbb0faa020c25081f2834b00fc000804b19a602c43c88d9918d20bac14781a503aa12923c8cd9918d2344407680e502220bac063802f0f221dfc3c087891f76217c04082a106321ab471581d5018e22fc056908c917f426c40181748f23031c0179026851f039408882eb018e00bc81387810f123eec42f808105420c4c18c82530d5a38ac0ea82030b6e031c7d38d570962016c23e80c28223) (ReplayFast.packedGroup 6 0xc64356864f0ca617d43928e41087a391a250c189031a3ba46df43f38072082407183310326020c3d487e31156088c11382a10bea0c6472086ad087a10e47238e430e4a185c32942259bf600e41048e4b01c60d0c85587af0f6a1edc3ee8f3f10be08c411a80af0c2e390c72284391c8217d42358225095a0a843568318841f31bc17580e31b36083c0de81c51b7e12fc6ae420f98de37ec10482eb01c60fcc0ef81ad08fa12841078d1501ea04f409d84f1085e0cec3708e430b271eb411a420f85d603b410788bf0f4512fe0ef84bb98ea07f2250c04303123f4c77482c11b7e062c68a80f5066a04721f9cc6f1c9637ec10482eb01c601646ae80ef068642ac3da8f3f046208d417186171c9a390c24e80c303c607547248dbf07e63fd421d8e4687e70bac63780e300b2127406181d51b7e06240c5896f1a2905c6025800102e20f761318e4a82e3012c71e8d9b000237ec19f81c705c201dc02a820904623cfc7ee833f05c2082411887eb1de63ff46ae881706de0dd41988e4b1a2a1c9407a8e47201a209a041c0ed041d012e000804b02e2020a1dac49b21610e0e2428cee83632034199417184c20b6c0b8877f041a3f3414983771ec63dac3f241ad80b6077c061417184c240e2041c04b010600fc00081711b420984661802f00ca1dfc7b184a482e336840b88261035a1dfc8188d94835b0b6c1068f631f9a1f941da829282e336840b88d9104c2037c16d820d067e1f943f387eb1e7e3eac3ea8787051a07c403282a1031200b404a41719b420b6c1068261067e1f943f38f3f1f561e1c1468065054200c47eb8d008107012c00082db00f2015401f808301be0394144817119ba3724738802f031a09847f78fb51f8a01946b48d1b1ce61dfc07a900d1126120c73a417185b608341c0829304c21f02041c04b00020984041410f999e01d4687410d83c204ea041c04b00020b6c106807900aa06c40d681c70512307c611810d19ba00bc032877f0f023d8c7e68fbb1e8a1f947d4829306761c441c1816b02e23d4c04187691a36176c08784bb07e61fcc1ee86171ced04360e3828905b608340868fd71a3603b401880650efe1e047e68f45052605ac3c8441b8ede39e20d6c001009606c416d820d00f201540d687c105261cdc1c08383183e337401780650efe1e043c28f6311263eec7a287d50fca3ea419d87110836346c7a98dc9031a020c0f984a11ce1106e84d84be835b00fc000804b03620b6c2c98c21021a106c6e48fb51a36012404a8099035a06ac81c877f1ec63ea43b78e790c2239da3b7c2ed06321a0435f8754886b19ec332441b80b60b6c106807900aa074c7eb8d1b01da00c4032877f1ec6224c3b48fa908fa0f5420d80c31cce0bb421a8e790a3a124473a459385b608341c087c1052512fe07681930ed205dc041810f0bb6106c25f83f31dc506c616d820d036235a41c082930fea3f0c8188d4e83630b6c854410d85423cec703404b800200fc025810d189a1a4c0d88d3b03be0bac16d820d0ede3e743f241b18d260b6c1068593037606c43b7c2eb0fce3eac40182928b27038c02c82eb05b601e402a876f0ff236441a187e50fd63cfc77987d51fba04cc0f985931b5e078c6ce47f981c6016417581d51b391dbe0c4876f19860d0c60d476f85b608347e982a10ff20a320d8c3430fc90436175810d016602dc07180df01ca30c462c8c8b031a06c46238385037a0b6c7f38c130f9e120424181f31912323c2db8ef8836306f417582db041a03bc0d8410d821a0e140868c9118b206f43b78c4703be016c68b4c91821a0e140868c91021a379405682db05d61dbc62381df041a016c03c80551c021ab418c82a1051a233480886112096324a700c2db1fce21547008c75040538062db84b119153796175810d0ede311c0ef805b1b3934a617582db0186318c23e82551826072464787fd0936324c6448619119a3ea415087ef063220bc35686968fc3077c7b4476f9fde0e161318c90821b0bac16d876f0fc20e140ef8de51efe34a408681bd1c25043612982db00b2083403c8055021a0c4a694cd291b6937960ef807d05d60b6c1068189031a430c02280f5116a094c08e8db5064e00e41558fe70fb6088a6f0c01b1ec10e163f082eb05b637847bf8de31ac6094c16d820d070a42aa6f1cfef1a9d37860c68d451c263fba3f0c2eb03aa33643f04d2ba15633ea3f0c1d505b63da47bf878b1a9d1dbe3f0876f0fc234aa694c1bd1a5134ae0ef805905d60b6c106807900aa030c23e8d2b04a6384c0de8fdd2022370680b828c9a5701640ef82eb018611f416d8d29037a07246f087fd093637946ee8ddb0c323ea43f7882f0d2e1abc6f14d2980b2077c68bc2eb1b391dbe3b7908b19db098c676476f9a2e34a46e08d631c26016417582db00f238040f18e0d0ede03bc69581f321821f4a706c2551c19384e12a8db49c030b6c03c8055018611f4860883e9b830b6c10680b105420a343fa8f852156358e12a8d4e9a53345c02c82eb05b601e402a8d631fde35146ce81e31b0634a43ce87d503e616f48144d2983c634a26cec0c308fa304a6b1cd1705d60b6c106807900aa062405881950542078c1468fab200e3fbc694cd83090640a268bc1bd038a35123f0c2eb03aa1f8466ccee918eb0f3c1d58394983b07541ca83c89827))))) (q (q (q (ReplayFast.packedGroup 6 0x57c24980371d320a84673843d1fa6010c03681a9013239c423982eb0d020c62018c001006231a411181611b790a3e1f583e90dd9088e000803118d2059c71681511aae00fc0ad8d1101ea074c09e80e520fd06ae422842080eb120c0414031806201d41648dbc806300046fb820b1b3200c402280751b7a06f40b2814d1c5a355c21d80f51c4a38ac02b84810106386c0ef813d0a96048c08f80cb875e0cd2041c07905ba0e047e74075807e038c01880451ec2094c6fb8d990096334c06581571c35012e0718045010500c60008d11006205646de4031807e00046fb8d111b3203b410580e300f200c466982ab00ea386c0ea820503fa160419881b707620ebc52a40319bee00f43d882530662057c7188e2d087a10ec7118e250bea015c00bc3d7044e1f8c00b40018062012c0008c6f01a639120d3cf47046500060258031000236fc06b8e448003012c018800119aa033472240b19ece08ca000c031018a00fc0218001010706ac7eb81a30586241c04b4001807e0004018804b07ba366c04f8d1504460bac6fd8209007a0cc40588189034e020c3d18f6304620cec60e40b184123ba47e98d5d054202c485542239c7a0cfc68a8223031237ec104808304623d8c3d142239dd23f4c6ae8dfb05423ff4104803d066202c611187e30f69012e018804b01a636ac018804b018e034c0588ce6844b09843f2417584c20d12058c0310096034c06780c5000202c413081751bba0a3c8144175816200c402580cf0002083404f8175044a37220bac20d1fae0a8414687f51f0a3f1c3f2833b1ea6427c0ba40b18062012c000803f0162098406980cf1bba0bac04f81d51fce1dfc19e8d0f072700cc03540b18096000413080310096034c04f80b100010e1610682251a3502c610682251ce1012e0188001007e012c62680b10583330c0668daa816302c46d080c5058205740d242c18162368404f8d01034a365401e82eb03aa095424982a118ea3f4a058c2c10162330c0648d91028e365415587fa8583027c68080b119861a4c01b8d948163031405881a59b22035c6d540b198220f0a025c031000200fc02580b109420bac06281d5097502c605881a5070a03147f78c4703160a3e0ef8f96834b0124106809f018a06ac14781a503be03d409e813b06761f9419a82b18fce048c7d584c30a960a343968792851f09541318e0e834b03140ae81a483570b040d58fd282bb068c83d40b18162057461880cd19150576175809f02ba430c15885db0726077c33180c9051e333a331ccc9006e36d22edce13019233b2250c4a10192035c67344a1999203346ee4393a1160324826415d85d6075466c82eb041a027c062815d04a60c4c150828d0fea3e146958393019a064c3c58d7e872742ac65e415da116033481440b1813e03140588c3902ba062e62c80d71915057617581d518c609547f38fef0f46311c3f0808281630574062809f02ae06940ef80b101ae062c0d281df05d6027c6928e0b051f1eec04140b185d6341c0768db5007a124c15080b10fa1069682680d72051062e0c580d71a49055e83d811183aa02ee1758c74809702ec0258001041a00c404f81110942083404f80c507020a4c3fa87f71f8e20ac2528253116a0e4a05dc0bb009600041068031013e055c0d28111822231ea0d2c09f034a33740668e70834b051c1298103041a0e0480a829302f31fd47e381790fca0cec7a941578206068c0d281568177012c0818001041a00c404f80c5051e198c05d811119b902ee0008031013e012c05d82b798c6095415b40bb813e0314081828f01620a84250820d051a1fd47e38103051e198c0c480bb0ff622d205dc0bb01e50a3e0c4828f034a30c40abc157056d012e0008031013e012c25fc79f0943372406b8e708563341c0648cae80970004106803f0062031404f804b02e20ac420d83f301da23b460a441b868a346c66e80371c0d0d1610682248563083402182b11842346c07687a70fea0a341508fd3013206a40d38799068a106a0b8cc7b1e9e30e2025c04b02e20fcc0c58e1287e70954687417180960834147815719ba043e12a810e82af094c0ab8384817708340b880bb041a3f4c150828d0fea3e140ba8ffd1ac502ee66e80bb197905c61068c7b188e02ee1c08ffd1fbe0a4a025c04b041a08940b8404b856e0624147804b1dd202ea15bc20d18f608961c0833f04233a74149420f841a0a8414687f51f8e1f9419f84931c0d02ee6f180bb211600f47e982a1092505c668d818b1b9102ee63d8c47068e3fb2025c1a5187100c6000803f0096366c107817104c200c466a802f00ca1dfc7ba90ab1aba02ec6df81bd056d02ee0ef82eb01ca12ea018c0bb0062345413082eb1b36037c10881a31b7e40e40de807700aa1dfc3c28fc31eea1f5485581f31aba016c0ef81ad08fa20fc1718e4d0ffa39142de8e488177366c0c4821119aa063405d8dbe842300c468a82611b36037c10880951bf60a84104803320621dfc3c08f750fba42ac1118d5d064e3c02018cd9b04c200c403287811e8a08940418dfa844b098401880650f021f740c4819319aa037c10880951bf60a841048fd4841f012c000803f02e20f746378d9b041e335417580e31bf6392c1048039044a35740ef83f31a2a03d409d833b0dc208d43f387ef1f7622b425080810542) (ReplayFast.packedGroup 6 0x1dc02a8e45006e033466a83dd0096005c68a40379bf6082402a8d9b1c8a095401b8d150096335401c8e4b007a018c6ae81d31ea60cec0368e3d05d63362036c07700aa0b840e38f4080c701dc02a80ef06860554723843d08763904721861707ae3fa411a403d81c6016423e8f79090a392472681d705da030a01bcdfb00ee005e076815f007a0cc4723843d1c8237ec725843b0bea005c7214031800200c403a80c5006e018c06780d3018e01b46ee40f385b608341c08347042101b66d58ce7032a0574079403780ea00dc0d2803700ea00c4000803f02ae01b40c584a1009203d406282db041a22d44b78253021e077c09d813d06761f9406582b0821f03cc06b82c91b9103ce1648e7080db016c25080c505b6083408887b10086094c03682eb03be03cc7f387db02f2035c08790830f2505e669281591bb903ce17584a10f62094c06282db041a3f4c1508fe7119a1f6c74d80d7021d01b616d84be806f01d401f803700da313402582c080db01d4062803f006203cc01bc075018a00c416d800100da00dc626417583aa0812036c075018a00fc0ab81d300da0bac25d406d80ea00fc000803100da033416d8175199e095420d417580620adc0ab8ee9031206a4107415780ea00040ab80d7029a35fa0abc0750062083402a807902ea055c62c84a11a8a1ec40778db504a60d0c21d843d0fca376c6e987e707ae01043b6415782f201d40628031007e03ce0ab80f282f300040bc8d450292341a0bcc075018a00c4000803f00da03340ab82b702f235a46a78255059105e60bc8149195d05e616d87b104a605241c2417580ea00c4000803f02ea05e46a281551bbd05e606280f303aa07f40d1817902aa3a640668ce882f335fc0668cbc81e70adc07981470312068c129817903fd088e27a813482eb05d469381491b0105d60af815519f501d6000807502ea088c0b08d90844705d403a80310002088c000803100ea05d40b082891b910cf62f68f6484470b6c1308161219107d601380f9216206b631086270dd905d603a8031000200fc0ba8dab01ca06b40ab8da0835b039416d805500f206b4102826102ce0cfc3f28dad1e7e172c6d78483039e3f720d6c0e5017a075c6d78483035a074c69d41ad85b6083402a807903960d1c7ee8f3f2022088c3f24175807e0004018807502ea03940ab80e5035a06ec0e981d703ea05446b441ad85b6015403c8205051239c4130816702a239cc6b485cb035a3d4a144c261059107d616d820d00aa01e41c0808305261fd47c28fc7017603bc1a381351e961f942cd82651d4506b619d8e751e5e1f920bac0e502ae05d20cac15b1a4905d616d817502b6346a05dcd7f0906360a03ac031000201d405d8c4d18b204440de82db041a015403c8c8b032a31ec0b2814d191a311c07a81df201a04f464784f1090616f480388930f3a3eac3e788830526168c0b781f4832b06f410680550106120c2408c8f19123e8462380f503c205c628e813c822331640ac8c38817700fc071803105b6083403c8001017601147b08253022236446d58db102ca05346d68d3b087603d46d4900d0c2e12046d781c31d81044601f80010062044407180bb05120bac0b881bb18e905c60228f6104a60b6c1068079035a05c40ca814d087636146bf90871af106b616d805500f203d40ef81ad027611f419d8fc8851302ec07180451ec2094c16d820d00f20a241648dc91ce239dc0b28e730876421c73342c985b60d120cac171029a05946c0411181c602ec0228f6104a625bc08882eb032a03d40ef811d077e0f3a0cac2db02e206540a68cbd1efe353a0cac171029a063465e417185b6377485e8d448223038c0228f6104a60b6c10681ff07021a3c14940bb81c60b6c0b88111017606bc17580430f62094c0ca8159210602641648db4832b016416d8d251a0e33ac0de8d2103be304a0b8cd9102b23402088c0e305b602ec1758111218605c47bf8d0f02b236d20b8ccaf02b23322088c0bb05b6083402a80790f623f4c12982a1051a1fd47d587df021e06f40a68195200e077c0f18d731b05043e6da8f431a0d02ee16d810f0f62094c1c2879f02b2372203ac03f01ca00c4106805502e204446268c8b00ea07f405d82b785b60ada088c03105b600fc0a38253022236546d8804b198600e41558073119a17d430b8da7087236a2088c03f028e094c01880f30312068c0bc811103fd05e60a3825302060b6c106838111da0a4c077817881e7051c12980e5009603cc83d81fe81e70b6c106838105261fd47748fc701e507fe16d8cdd1c0e39dc01c82ab00e623342fa86171cc610e47334171807e0394018820d00aa000403681ff189a30e403a8149188e016c19e81891a5205c219ec075058703940fe41ff807e000401880e505b607fc01bcd011b2a057c01e82551b5a124c01b843d0542330c0218fd3035242e404c41ff807e000401882c303fe044408741ff807e000401882c303120b6c3d881a904a607fc0e980bb041d0b2615084a2841f00fc00087b104a6010c072803105b608341c280ed11da381c01e815f041e39cc04c843d21710b0e07282c320f6043e16d841b07e6043c66e83491c0d043e106810e85870b6c3d882531dd207fa111c2531b8101d60dd81d503ae31ec03a8c8e80db039416d8c8b1b563494705803d04aa)) (q (ReplayFast.packedGroup 6 0x1adc7664e1b8a6a14e429d8b849c2719c42fc48398c3220e2708c56b09721352707c1cd1c1b13f409748dd8c2e097c16a80d5051210a400780151b511dde1a388dc895f1ddc2574019804200641d683b10239382e1068ec09c0f0b6c7d447558d061d52700c0391dad37ee0a781bf03ed339e2b58ce69bef21047d18ef3107e002c0974de58bba180a6f1c6eb0dce14a26efc5d90bf118de17090588c6718dc37386329bb706fc64d4dd99eea04b2208c4c30b0610426ebc7010eb11a3e344868e98df071463745ff844219cc2ff41a5802a001c0d24d178ce6345a6e9c5691d69372625b84d499ef017c02d84c30a5130f60aa8c3c986b053461a4c37987a052461b415b82c2056c0a88cf69b8308e47a681349b7f36fc71a8e290c1e38da6dfcdbf1d2a184474b4dbf8c2e186475747e38fc6222a0dcc3b1037136f6787886d11151f7608487da844f082441e88430fba3cfc4558227046a0d7c3284db584f636c67b0801d0495019e3c2884100ce10826d7c65b0cba18ba0c5c1c1031536ae12d83049b530b547604da782a2429a3b5c76b046536861d483909097082441cc2e304651e5606384890aba0f64232844b1096213c7e188390f2a01a41fd821b0109367679588589b3702fc05b82049b330f8422c484d889a1a5c443884c9b2b09d4182417b8aba05ea6c8c1cf05ca41126c2c1c501de04d2502c053039a3f72364c2db04711b1636287450d91276607e8519028506860e58134824b0684092496992d2276449c810914092766082810b133925a64b489d9020e2ada6c0c05b018534ee03f83a51a7535f638187269af7130c6bcc71f0dd935d62ab872c9ae707544664d698e021c9a3d6c5710f59358e2ee86069abb1c7c2914d5780563adc274811303f9353e2b4858f0abd103e1d8868901260b2a200c401081e00aa69dc19d1e361362695c2fb0d75069e0d380689a530d046fa4d2190c2346e43685029a2f086c2ff4d158bb21bc47634d1188c211946ba4d0f9ade0d0c70e4907920e171a683c5591e2515462a887109a033aec3ad4809901233ee43484d499e7161c23c4cef8d161d6a407c89d101d33b62be85490bb533ae67082ab1c11335e15582a319ad33a629f8ce78972135a66ec4b70a6a135a429c8530ef61ae266cc853113a17e20d4c487035133567d8875a832734740c98cde99a7163c2b04ccf9b4637340c68cde8efb1df426b4cc9916623d220dc41b1065330e3b484d4997b1bbc39388d3113222bc36b85fa99270bbc109824c99234094647cf490259322636986db0a01320644685c698f7121c1ed842920da114263cc5cb0b6531d630c842698df03bc4134c6985c2073c41f45a58b721692631cc630b72170c6ec4c639d1616f46eb4c4d83b60e340bf4c398e121d6a618c0e5184707540614c2181ca075c0614c1f8cd61f7a477c8ef11a13076215802a9837118422e8caa810302042104c159966054c64d46678cce19ec22c4c1381ba32c2608cd7b1afa18446aa41a38902068c2134383870633cc2458ce6870711fc1c1496f8c560942483c891119523b6069847f104d233617880c2917f19ec33040eb81d603bc64e482780a63e02406c5e710071c7437647fd85a60bfc3df8ff8851b0b4c10582a305191fee247860f08451fe635983048fef076407d81428feb06fc7c381328fe70ebc19b47f185e20f2218ec38d1e190c5618e80b5062906e62c3809303711f8e75d87588fc31cfc2988f1e8fbf17642fd47db896e14c426b47d18c3a228444b47ad896e1eb23e0c5c70f77224447c47ad8a621d7426b886511e91ea62be84e68f4f1c643d1c7610e55049607b817e8243049400d81208f3f139c37586068f270bc41e847918cee1d523c5c6e91e251dbe04982ce8edb1d843aa476990d2232a388c7171e251b862c785690b8d1a4e43188990bf21b6c26a468f812611ea208c41109d9198e38f852c8ca71c7c1ab4601898613aa2f0c7650ba9176e26184e88ba7155427345cf8822181a2cdc2991df9165e2ef865e8ac70ecc1c844bf8f96232a25dc8630b2a22342e244a388161802250c7510e921b02249c58f0ac511b643e841b90ca135a1f9c83710ad0fa6253866d08d90f761f885f88787178c2f0802a83f707ec0fc80c28713042c0cd43858aaa17321a4c2990cc10d16461832110360e22164cfe50e4d0b0614c838e856f0c841c442b185e20e347ed428980aa210c7d18f3f107e0034119421181ba030a107c7510ea611ca0ffc61d114e1fca0d4c3db034b108c0d1d07700d1065624d81d10a2a3ae40fd85ac821f043c63982e518f1062e16b83ba82f300d4068827700d105762f2865e82af0b5c088cfdd105a0eea087c2d905ae3202076c5810371020683b90268087010c04b407581f640ba036c6af0c1e1a5a031c3410259012e2e987470b9d00fe040859703e500f60e087f0806f072c1a3812c80631c9432940178546082c7df4001807e00040188e11002e31bc01b81611b7d00de00b8c6f04c2059c0a8815b1c8e357468a81d301ea04f480684f10a223924721848d006e335401780c700d21dfc41d8f99084d00de0728f96802f37ec10480171b7e05940a6815904aa391c6ae8d1501ea40347248e4b087a10ec7bc8e411c8601042fa861707ae108c41e88430fba3cfc113835d0469005e6fd82091b36) (ReplayFast.packedGroup 6 0x2b167538ded0b7a3ab2560c56917011c1e38087070e062b9a55dcabb158a162c5604abb8b2a163c55d4ab38ae615a45594e7da18639f42e18dcea18716ec2dc8dcaa183373473d85bd1d0123b603d88eca17b42f41ae8367144942f64b8835b127d42e629b8543130542d60d981b701ba08121afc35f15be0d744c750af95ae0d744c34e798986161473c50a9898639e2853c3a114e142962ab872ea1431a3432086b88b9f1a142e7509f8e2e1cba80cc735203142762ca8f24a12b07b4483508d90e221f2845c67f0c11421e25e855ea10b0e8453550358742088481a4b938b1e2e4a841c7610aae3b5283fc2e90d8541ee5a08569169541b61d08a6ea0b7009c00f811ca0af012406f8094a0ab16742c78b9c956b2ad42b68ac28827160c047841308f53e260608f8886bf0d7c1b58970a0a32cec2b48b4493df27b42b489ee85931bbc164504d88863f4c23d504b8b3a2e62824c36906d624fa59cc56f0aea2ce281ac8331e22226c19990350bf940c68188b4aa08f178c30150458e361bb2820c365153140d61f8810309d940c62ba89f696d72dac500857314192dae2bd857516d52c468188b110af627ba818c5730aea279a2b1cf2102d2158a784cf091ad133ee33988ae913f33ec44f50298442087450d4fd59faa275a7f6c3a31fd93fae2bc8fea8117161c0454fe79fce1d62812c103066540860f3804aa03715ac2b88b38a03312e4661501787ee1a4a7a9c2451ea50cae1958ec696d315ac2bb857116d140561b5894ea027041c4b6500b8afe1732804c68b0d89401627e8cb49b6b038c6da50019156210a7fec6df06653f2e7e5889e9ff716543ac4ff986221b2a7fad0050d953fce38e83589fdf02f40fe4cc38de6330a434c6f310d2232a7f6c3a113a13fae2b889ee9fd30d9c4a7486990d23a2a185c3110616030a7f3c68b0d813f96297843e9fb71c643954fd78ec23c62677ccef0d813f561d28a5494071d0403f87cd033927fe58f857513d127ee4ff8fd513f615cc5014fd58aea15ec5b249ff8aee15c42bc89fe93fb27f47ea4b67940e15ec5b34fd5961a15ec4f44fcf848a18d2761ce131d8635a27e5c86909b53f263828b369f8b0c3c36547698ed2136a7dfc595120d3ed621f804708893ec67d881db07293ec61d4838e9f531c043848bc69f4f3bb42fd4fa185f21b1a7ccc36b130d3e5e385859d1d693e3605b80bf03f93a2674489f09f1302fc1e84f078b8e3c1c3934b938b2a2e4a7c3c39b15d52bd61cd8af49f030e6c57c4f7f86d626027bcc36b13193dce264802a9ed70dac4c44f6986d626127b3c2450c6534c6203868e9a1334246984f6584aa18727a9c71d06a93d367a68aae9e9f1a3432088c89e9b0e8c4fb4f4b9e5612e429e846c9e8317747a04f47897e06727a2c5d90c7619ac66c4f438e121a343ac4f418e2a18ba4fac3a313e93cee1d189f89e730b846d3493d8216042449e4f2f8e8e1b02795c4b91a9d3c8e0158f1f89961bb2787c7650d812e6e2ce8b9a9e0703d41ac4f01899604dc3314efd8216042449a4d0b81b24122631cc631a153bee43c888a8edb1bdc3b64ef98eca174215bc39b056d3bc605e82049dcf049c2814ab98dde1bcc55c4ee38d1a30e276ec1d101851fd602987f49db71ccc45788d31ad13b3646987269d1307b44c44d3195360e7c4eb41ff896e07fa4cbc537132d34be204847a9a17342c69685bd1a610d161cd8737068934261cd83a313bd318e2978d090b72170c63184d31a1934266848e890b763752684c4d31a5e16ec684496b8a7a14fc4b54d3b8af234ea426c48b10991e560198794807f032401f4ec583863fd2041c1c701053af60698ef09d73034c722403d82c200f23e8c63b0fa1019e06980669b570b5c6d54da784c2369a6cac2d71b291fe606c87f898d3015463445a5890616920d1c0d3034501b6247806c83eb12740fa477981a61de271ec39f1c790b1e33e82c68fbb15c43ee4db585d236d2674c56b19d105ee0e4817a9af71bec6bd4223839a088a63ac48f18e930c61758c3098f3075c63c40638396018a249c56909253abe3b286ca9d4b1a04365428b85ba0a2a474c0d711d1239e06a88e691c70b7c47145d38afa174a751c1dd03011a3e2c3868e983f18ec60f496f85ee25ba74ec1e31d491f6e2b887da919f031c46748c18ec623022cbc6790b2d15463b185509d370bbc7624e978c321daa74acd9d11d13a3e25385c49d17042466e4e798a96139a73bc3a7071d39d6174824e9ce7224c00784209ce319ac2fc41a5834a08d2733c5df0cf2180a333c6670cc1398e0a586369cbb03443b54e5b9e92409a72cc3a7072139561eb84248ed706943b54e53841209541184e51893e078c2d846c9841a1b22727c39b12c527f62b585790aee27f20c9c1931b4539362be84e89c971c3c382870b17a9392643e887f113623e42fd86d31dd5391e071831a879b14541e64e458b8612c2717c14d01de06340648e2e81b7082417082308087036c0214e43808a3b6a720c0cd090a3b5a71ec56f1e4538ee2f4802a9c6f1c0475e87589c67058406780649c6301042fa83fa9c5f06fc85a80629c5b0eb419a4e2b8cf617ac22a865e9c530c4c341831a8eab03940fe820506260c6c2c083b10eca1d52712c1df07a10b1e14c82c68fa3176460f868d0fa1388e16b80d91c3b))) (q (q (ReplayFast.packedGroup 6 0x326c64e8ca301e63292730c1bf20e604b270bc07905a60a8c7994e0585a60c126a5c33f1a9537d66fa86171c0a17d47304df59bea17d470b4e7d9cfa4302817d02f00361e6285ac21305de092a7f1c0f51fc604ea848c0e3212106ce85a81d30365453607d914ca33b0384102519b892a0f9c85848ad8c22212c3f788ad0c9d089e30b8227084546661448423232f003c00a8ec093d7260c0f689eaa32b2d344c881ed13f1464e24884850b891a76248869ca32303d409f518f85ee093a8c6c47f095943362be87650709180e19a87510c0532f63788cbd0da61b447d34cc982321fca545ccc91dd52a0654089590a7a254a4aeca83151614fc4ae4a818a861504540480d8dfa20321b8c33f1b2a43341b8518b8fa20cfc60f51898bca18c28c3ceb709cd46163508660a3071d4c2745181876608a41aa4c1f9dc63ebc60f517f873e22ba8bec0d909063cca8bdcf170ac1397616a8e5c909b0f6c307884ca06f014481b4e3188ba38c2112c343044945e607085d4a2ef0bbc0615175890e0f6c2104ea381f63a8a8b9c1c5025d413e0e6904e8bbf19f42ef8602a2e3034403445f38f0a409a039c5f300e545be2f28348a2db15cc457516b87560e42747c5731d1d45a6190839b070d459e281814d0b8d35661a0833f1ab13bb67768e12a1ff163c87f4d2b8ef634aa3bac73706421dd23bec77d0e4d454e4318dc885830ea416043498cfa0d227f6c62b22713cee79d8ab08fa31c243e847f985b21fe27f5c67722a5242e2c1890a93ff3fac4ff4fd59fda3f52163c3a9058d45963439046a2c70e9c19b4f7d8e662c0278ec2e51e39089e13782269bef014c7be41578382055a23bc0531bed11d623b874f08e9365619f80da81030b5c7ee8f7b1b29019e0a580671de6237c0098005010131be03b8c6e99f71bc467d51618b8a1eec775515f8e0a14ec3934f1b8ade12e408384d71e3638f28aec2ed184123be4778d68a1fb04dc6f15041826e0d6255ac6e902012ace5598ab4961b2c34587857716390d7e87e835f208140662b59018a22b1c0488a515b8c521bb282ac1e3079d2eb605a8ef0824701340914b97a0aa2e5c5d6511f805605f41c850cf8e3e433a725ce4b223d44ae824912aa2b316542cf436386c628941b2893e86c70db41b1515783aa1e4a708ce111e55455635191510d8d2c362b5856d16192c0639a87371601454e34f8660957f1d7455f4f1f8e363c7a8a5c0c12295454617382ed0cc1453e173829ea29b076409e4fff817a3ffa189cf2d05d60c4a8a5c0b7062545260ec80fb0275451e1f0802aa28b04bc0058892a2870fb422c4ae586b20d540ef813c918f3bac4638ae4a21302cc8844ab98dea2ae288ace4b2229450617a824ca09341244b1836d14413dde7bb8352a27f0d6489ec0fd0dd944ee33286a3053d144e28985090dd944e617b824ca26f0bdc1284adf95ee0edc56f4b978b2a2e5a88cd11d223144d638f8f1e9873161475b802b022613a23afc75f18722ed42c78bbe99e7024c679513393222d841b58ab0868b1bd41a24ae58e122b924d8c7070e4d26964d289b10b3a269a898c9b7225f162c4d7512d8e421bb2895caaf14720d9c4c750f195be43c451c512995d60edc5684c7b8aba31ea331c1390cc5449e5a0858f1695449607c86eca2470d9c4c84083841a020a890caa50b3a2a8a88fc7031745447688e8533223a15044c1511d963614ec4c0511b897215ac8685119964e2cd429a898ea22f217c25645238a5204342914fc99ad23f243934f798c8e3de288ac7091741444e05a80b307a1405680a8a54a2232a7c1b5897e99df1c044798cee9eff3dfc550510f85d60f42886cadd06ca2632868d0d11185442e38588730eb1442605b85b4a20f1c643b14d0791e61d6a3b1c7631a0d2e664dc853b173126a629b89a8a20b3dac55449a98a8626a272cce59167540d637890349c771adc7dc45e78e361bb42f38e3a92171a0448545638b3a158a439c8730a05440e36f8560a203217c3ec50ff8972158e46988d110f63aec2b18560a08341044b14f699ed22a9268dcd1b11a143f61af8aae8bb7152c2ed46358e3a09142f3842d0c6943ee340847aa1f3132440650f795b243d61b28988a1e73fc425550f186c2263a877c0d90d660b647dc479b82d21e6c5a050ed8a8214cc4d34d0190e2140a45ccd01117143ae1b08a30a14b1c6485247c18f823baa45bc6d5116d432638b90c8a14f429c55847e38fc6171a542c58f150926962c78595134943a61d08a68a1cf1ba439750e58e321cba5bfc5710ad22dfa871c36112c5438602f9080851f0a3c85845b18a4e14a424d85b0a1bf06cc0da80490245437625b8d208e271c4c28150db94620db44c350d986da260286bca2906da25fa1b1c36312e136f66de85c4a1ab15044c343ef899210ac1f74145828a171a7f3c8f31fcd434e17e8a2ea19f13243764e598b1e12e42b8853d219e21f447a8cd31e4205a41d98e58a19f219486784d6a1a321e42b050cf82060cda708c87d10ca38427f3c70b0b2a3f9a865c5951e85194645586508f270e543c98390a193154c39750c78ec21ca2862c8af11e61d625bec5dd0c092da638e84330c692d8e5b48b6296cb12e445b4b6396ca15cc2b48b6296cb2d942b68b7ca1871b546614cd38972334a836d06d155d2b9e2b8856b1759) (ReplayFast.packedGroup 6 0x27044ca83250176130437988091e96118c524409993fe3df40c68121009e056c03e80991322262449a80bb0f8e33ec0cd894d02de255a04cc9ff013107ce7be86ad0dfa1d343a5818d21be04844ff815b17b2026649e893112d233ec05d403f93a619dc304834d0676076c0f181df03aa06ec059803f0c2a1bb429586fd0e9a1d2c5fb847b1ffe0254129818921be03a404c82ab03e62f8c5f08bdf17ca2f9c2fa85bd137107ce06790390efe1e147ba87d5026a07cc60185bd18090aae5ee8bff181a302c0698c90813302645ee815117fd02660b0814d17b500fe35f89d3078e3df431586770c120cec0ed81e303be07541d981bb01661a2c20c805d04521ab42eb8657042a3fb40158253061e0264074847516c600fc0438ab9226602ec457818d988e468c52a40bb91e633bc3af4087867600fc23a8b631efa0c9c19a80cb07320dcc36786d5106622bc45288f30c3e1d6c5848bb7142a46544e38f1b171900fe043847501760aac62b8c4b18da31846228c2f190e0ab40a6818d007216f401f42ab88d230b4615814d132a19cc4a840bb81a60aac23480351b3a01a43bf87891eea217c09a80bb09590aae069846520721dfc3c48f7510be04d46a188e91aed021e3ca82ab1baa338c01780868f2b11d4470437388ea2d8c7be83730f2a23866458c8518ca31c45288c328f2b2384155c035010e37746c98db71bce1e5466540879c66033c3bf87811eea3eec09a8d7f1abe32fc69e8d511a220634155808686e711d45b18f7d06e6034c47080351b3a01a43bf87891eea217c09a80bb1b06408c6a248e1998611944c0437396c60dcc62b8c4b188a330c6438c830aba05344cc4373985a30ac8ca814d02661ed43db881910be0dcc47488e0a37f130c8df51e7968a14f459051a3988e0e7454d4d4793a60f2c1df835e98b72b641db8af08a1f143c28386ec94e3296452d83b714e1145628a851b1e4d314662c8b29132214fc2a08bc297eb0a1412749d398a22fd44e94c3d987a316c0a88d46987b059c61e49d385ee18ac628919b13a600748f349d38c5631448cd89d3234625bc0128fdf81963ec608f83389c9f2b7c5b04c5995be44a429e8bf995ae0edc5774bf58c56466c3d5852a93a7274c62c4bd997f22fd45ec4d2585163f7c6c24c5998a218ac8cd82f72346093a540c3a91f61268e59389f702162aba4aeca8112b924f649e89a298a7148437649d398a218ac17b919b218e274a52bc47b009e161c09049d3a3ce08f41af49cf8272252e38f8526926324c44a589d30212273a4a5c105020e295a498c9531262042c4a54c518c5612748f490b107d70fac30a4c4787420e6c52d4099861e026404a8c418b0e11ca61fce4f12ed30b662c8c51185a29446294c2b9882311c61f8a51185511960b081511a85117622e8d2508ca32c222ec46b08ba32ba8f4c67723d136760698d9d1d2947a631582f70cca08548f3c251234704e4329518d829604ca8c4c49d1fda18ac01490b0a02706fc27b81329c8b1204722485788ba3a54226c8571092113274ac45d23192ff6171826520cd2fee779878500d52fde37b86fd061e44aa5fac0d317fa2fdc5fa8bfb04e23a526fcc49111e11a6616f86989ab31a7c8c44d0f9a1e37e413c8c5c9a1f09b41378c6a93b73564687493d927a404c4ed5155a2aa24fa236c4b908da157a8aaca3103da272a61bca21205228ca61ac67722a9056e0ad8c35186d11c623891a2a3cb130c82251e3880e1a1270ac4071c29478625c810709ad477e2aa85e09eb7102c8544ecb87e242a20b6c6891d9505ae0b5816d1eb547763a4872aa3b732842fa8caaa3b33e8c21151d7903645a259cc7490ea23f123b6c6e70c051a163428606872b1a0c3b642bd87520af4175839503b6030a506ca070ae228324f7cb3913dd475634384150c0d025e14c83a9058e0b3406f8096a3a70e942ba88aea3a31d3c36051cf8b7a070c0fb4fcf84521872372c49d055d1b8e37286e308663f3a8e6cf490261472e1878ea4a39341dc0354835907620d28e3c25104f947163358cd98bb233625c1cb830a86267a4ddc53d0a8226ea8e1c13b004a09428e0d15d0d8144c64d29131137d3cc606c8f30a37f152c29351bd8e1a1ccc1db839f19a946ee33e85e50cc11b0e8c78e750d85264e4ac807f132546e60f185aca36f449401551b58df60d541ac81df227e35ec09e51b38d263b328d8c049013546be89a802aa2bb127c8ae48738e1621cc77551878b0a461a15fc2bf062946b6676857d0a923fae02684e69d2f17947f54e158d0a1822276c58509d92e865d089c50a6a2e2a5e8c61723312f1e5ad8af3076e2b6a5e2c48f1d2d2946155846514c1031e0638068949f070406b87a0949b293413a826f04c637ca526ca4d04aa099c70a4a4d9c06096c6fc48b78b1e3aec43c88b70eb1292e2c184ee94931bcc2bc88ae8c8729243218a4d14a618ec5284a49978a293c52586411491293e31e8647149d2f16322864b0c9a2f12321cbd11796190c5e34bd18c7e19245e851a1806646828d5c277207146a60199026a34f05340b0816518914696892811ca347125c6cc502da05a0bfa69cc1c11a71468613480649c9b1554726432386460e1a8cfc1e1028130d60ac8c34a1833dec4734c3583ce056c61a4f3185b23cc43fc47fd84160a8c3fe40f39952)) (q (ReplayFast.packedGroup 6 0x38c6538947138f09d465b494781c2327c65880e3194e01c421d8cb719661adc0a785c31287251c4a187650d961d3c2f049c390b221547c29144834b255c0d249b980b241f23c6c33b06961e3464d40ed9d4603b41d58f349367070416b8892933b09e421190772071266603c82dd107d1196240847f090612146568caf196a32e4232919a92f74684650447182ce25ea058c05901c210f40eb8cab087632b465883d7090232dc1138471194e127c06182d105e60bdc6528ca3041a185c12f80b0932b06ec0df81bd1936327428680fb027925ee8068cb292d30d2c651495b8846255e30b8cb6929b00cc0d448b184260b14658848100ae32dc11388b1193d24c60a18c9a9163084c16280e319620ba4652807900ba424471486ad059a1d241d48ee5196a0f3c4748ca910be0b745274875890a32e241ecca10c0a1fee00e8f608f8f32946508ca7058a0a8c3e34605842a084c65280e3194e0b141518439196e18148ed87c784d62872328cc9b00a6329435f8f61018a03840718c9f194e06fc1338e168beb02a480243f387ae120423882270bea329c06c86b70b26185c65182f70ca210843e38499195e3a541f98e308f8f038402c82af0186326c0eb90048ca317d402083d7107a20dc7188caf108a1e2442188ab0f2a30a423882270932329c35b86510c9d1e5606980688ca3183c65c861719460bdc02e88450f123e8c240805701b205e44588c2901c2030c0dd81d5107e0b5c65445938f2a108a113c471006232cc21e8cab07ae03842408ca123b601041378227194609ec7b08339003a44e43058b7d0846288c4a2884306d61942238c031196610f465583d719721abc2c98ca0806300c4238459384de1f1a238c4191fc900c607080590902015c02387fb001e00541ed8caf0062164c24c84710c2e107465182f7055e030c64d81bb03ae075465a8ca90b72388c65388750f6e1c940aa88770a8d11c607080590902109c27884f709e6326c65a81d30f3245346c0915d0152094c64e82f7194e32a40e38ca301b236a2018c0470ff60f6c657852f0902106465c806d0c1e329c3928031084e13c427b84f3193632d40e9919f0f3204f423890e504f603f42748633174100c6357860f01c2210c455803104a63d823fdc9311972183c3fd86af108622ac018893d84de3282498c0e10902164c21184210c2e13dc2798ca3193632d417b81d3093e36022c9c0e100b2120442088431f463bcc79f88590b2621d46538931127121d6070805905da457461880c3055e32d465481d1193603ac1a0904e8b273e8c42c88431e7e210443a80e10902030424f8cb509e616e449c8ca70e4a151c0aa8f6119363284129827b1946185c6ca82090b2632a419d8e249273036435b84b0926316e465a81d701860b4417982f7194a328c106861704be08ca470ccb3087a32aa458c07b195e01e4652806d0cb632e23e3c60f23b61fec3cad0010c9d1e360a687b88eef01543d08ec1109e0054228475f80f2382a3adc25f196d1d2e12d874b100a1fe23a5c619091e3e8c7e38423002a20e23a1c0d905c609745e246cf81aa070c31046bf890232c2313c62718323292313c49b03c60164466838d01c2327c0df8f3519350bc604e861104be381c3f7882f0d62184412f82d51e6e124465a81e30c4e083465282f120663e7411b46278d62184412f82d5206608ca310c6b10c22097c16a861f001a1e34119461f85aa01547ee8615910e1a5a287c611034e2ff2283c0ad196201b465686b10a56116c2568f37110e2172231ccb10c160b540d3806105f62fac8338481090a120c6568cb9196a017c2328c9f01ce02a465487771936078423141a7800600340d344c180f611fc833446388661884231813d01fa200a234d03918511196310862717d6075c1e686ec88c727640d6442b9936305482c43eb996e01b603682750ff101b616c8801108e01b21c5cca705b21acc12980d9196e0dcc42187870ff6002403443739ef60c12193c263196d0ab634d85a5110622c2155c6af196107ce1c583b11e1900b6315849d005a42c48cd83ea805b274c0f181d5218e00b42a7804a805b274c0f181df0856351c1a691bf005a1bac28384cb0c2a14ac0f9805d005608f415580cb22550aae02e802b047a3ec489541f3803a10247f6806f088d02ee7c08ab0810f25fc54f836b163100fe3ad87010ebd00b64e981e31a8e273c21d8677069a00b414286cb1fda1d0c793402d93a6351c1e38f7d03c6273c3158677086e182421d852f069a077c21591bf09e2076c0ea83b303761a2c20c82290d7e00fc00e801b005a3fb4129830f03e6143c2eb8657010e032c55c818d18822d8c155810302b602ec15688af12b60c9633a899485570aac19280bb817644ca192cb63055a2622155cab902b6012452b8b63226602ec45782ab1f521d6c47a88a50c3e2d3a155c86316c6118a04cc67306e5021e29786ad01320cd419c8399041e040c024808705560c9c192919514262e245838f1b17650c9605d8fa9103a1d6c47a88a50c3e2c0c5d78a0f02de0c941c3432793fe3df437883270176218c457846399f619c45398a7719d229d2193d195064d0dce3388a7e864f2ca457c8b431e3627e2155c9ff1efa0aac15680bb13210ab637888af19f619c44a842ab93fe3df44dc897b138626cc4ce89391f52) (q (ReplayFast.packedGroup 6 0x95417082310fd63f1c779883f001604b206cc341193501d665b80b107e632cc4548075016324f465b407580622fac05881d300ea329c13d82e90ea901d60708cb7006202c41138cb9115a1a4465482fb0d62096403a80d884b332dc65c86b105ae0bec655847d0936125465a8cb10d8a32bc23a845d039e01ec4948bdc80eb00c4650869119520b5c0e980e100b2030c8bb8241194a01d4151820b193a0c043df828a844f0bdc37240d9816200c465b83f3205e1e646598351003a1c943978fed19621b1465c86af14a502c60188691195232dc64d80d9196a02c424d8cb3044e0d0412c42278062016407081d701860bdc65c9065194e205440287f91961036601886911952326c0e580d919720b943ab8227055a204c1a088250781089e64d80d9044e182c0188691195232e43ab81cb07e632cc27a82ff110a088a17fc0311926329406c8cb909221a446548757196e221c65886af0d31036601880d90f6a2064156883d1fd90ab60188691195232dc13d8ca706820bfc659825982aa1fb2113ccb9092200c43488ca90eae0b9464d81cb196e0fcc65984f519621abc15642238b4a32c206cc0310d2232a4070805905ee127406181d101d60d041114031806232cc06c80f3887632b206cc031196602c465a843d19561f1c12c8253194632dc070861707ae123421188431f463cfc42c8e07194a0bcc0798c9b055e12646588caf044e329c06c86b71d2903ce651825904a632dc30b8031196610f465583d7016232d4246842310863cfc4208ef3068608d4008904e806332c43e3825904a6328c65b80e100b200c4656849d17fe329447080c3055e07540e880f291c31f1c12c8253194632dc17c82ed1952329c06c86b7067e36ac77f87e48f8f1f1c456c43d196632dc21c88a9996200c465647c7996e328c65c825904a61f1c33fc2ab196d09666518cb701c219fc65c8f611942011c12c91db055622b23e3cca123b622b233fcca3196e22a4653825f11c232b45ff8ca5087232848ed82c519620a8c3e386b70c1219fc50f48e1996e097c1f98cb3006232c21f9ccb7196210ec65083f3195922a665b88a9196210ec1138cac9153328c454833b1966016465b915d196a0bb40708f15054232c41138cad093a2ffc61889b9055e329465481d11936083464e84f51a4922a66598059196e457465a82ed205e326c27a8f15054232c41138cad093a2ffc61889b9194a32a40e8820d068e349464e4691915203847b08253194232dc3488cad19620fce1f9803111c122a665b804719563284348826f195a0fcc658469180b203840ea82f5018632c424e8cb90d5e126c65a847d0d22329c13a80d917fa1c942dc84b110b222a432a843923b51a460ea82f517d609ec3aa42ff83960b5c21d8c2901a2369c0a8827319463e444168f7b07820eec17f830506ee0a843568e9b194a01e47c9847d0d2232e417b862b0d552ffe24e80e100b235cc1798ca901860abc17081d703a2326c65a834701d6088c3da8f3f1ca63282111c22317fb10ec6594bf78c2e1844656906319712f9e06c8cb097cb16d465a4be38396014c1a38be1107e3f047e3801104712f86005800d1b812f7e17a874b19452f763598d0a97b706fc0e08bd999360d2c654425780f218ac6568057196e031405b80b3016a095c61480e1137232c464f8ca709021adc16982a304d63ee418181c3101632d442f89951c8a32ca12bccb7018a00cc13880690efe1e1c12b8f7b194e0b4c15183030fef1adc65842579962095c2408485195a18ac65c425781ca327c65880c501663dd441d80330c1601e45f58257195a068c46b84f100261fdc05582dd05be32a465c86230c522e2464d814b09fa04b465a833b1d392e261a5913d02851fde02888f11126326c0de81c1193a32a41a587f684af039464f8cb100661e54305877f0f0e1e247b188ab10be095c651862b197232dc13886af0c9e3ae48ed8b07886e32ca12bc20b05b6095c1194b0381c630a401980e5193e32c406280b5037e052c5818ca3171211fc2408b07195e32b412682512336094c19d84f100ca3d248c64b89818a038c61480e5193e2c0c651814b037e00cc03c80b7016a2fac5ec8cad17120934128825306760194478877f05ba3dd46548133069a13c41474bd981ca327c0718c29029606fc03c80511962031405b80b300ce13f48d484f1196a1dfc3c48fc31126217c4cc82df195232e460b86ad175f41742d94b89818a038c61480e5193e00a40a581bf00a202dc85884f123521dfc7e18f75133204cc5b1cca90676444a583cbeb08fe12042418caf195a32d428a919a960706fc16d8da694ff052c09d8c9a94eb32e4539c60f196d24c627884fd1261295e0e681c90386326c64e8075193d294617a8beb004a294437691350e360942528c0e9004a049c0ed84f105ea01743738623049a0944129833b14a204c43db8ef3108a1e1452b8cad0cae45d46574a5783b6127406189cf018a11a2528cc9b02aa05340a88cb3193e30a405880e1210214b2527c83b1eea293c19d834b193605440994a4f8f060df4656860b084d287619d834b1b0a326a4a4ccb30e5e059c3928948928732dc35b82fb03ce039c038843b1966170c0b282751285284e28e8cb4941f120c81f49ff890a32c24ecc1e30b691fc61c681e30fe1274e6d38ca2939f) (ReplayFast.packedGroup 6 0x35465080b1037602fc5f581df03b20d4409c8ca9193a06bc47f8963130624d4147890113160b5c656841f083a3e0c0ab8219043e05aa068c0b1016602f406881d903c2074c64e81af196a327c1138c290f0204e47b0801d049a0ce449f860b01663d840238cab17da0594659843b196232b465b8b7d090216f41eb91db148a164c52089cd1446155435a818f032221a451e422781a2074c64f8161016224fa068c0d1044e32b42e08476844f32dc3c0833b00ea327c1278cb9193602c40dd883d055e329c06a82d90d6205341138133060a3dec3da44778f020cec03a8c9f049e32e464d81bb091e1b941578ca701aa0b6411384768dcb02cc3fd46519de61e1481c424f993602c412786e50b82184e0a88c288b83326c03a83c1829a327a1dec6b70902164a127c0b3003a3d84068cc9b185203441278c9a81a3054464f81d51952075c65a81d1193a02c405e83bd049a092c372860b067632e43dc849105ca1ed42e0888701a20f021decc9f03aa32a40e88c9d0162084c65283970702289a127cc290162033c0a5824f19721b94650803300ca1dfc7ba86130376076c01180eb025d093e61489ff06e6052c058824f019e06ec1de80650016323a1dec65100a202c40dd80cf049e3c2c7b88c9d05ca076c654422789e2089c65984f7195a462465883bd1971089e21d8cad09fa32d40f18ca9044e32823c0c0b3017a36c23aac275194d0c5e18b8ca68dcb02f41268cb71fda32b4125833b0c1606ec3aa8781185217d465a848d0f8a326c27e86e48f8b074c64f80cf20721efe3c287d50f330fcc65845f583c2078c0eb8c9b0bea327a3c0ccb7087a2df48ed89448eab3fb465680bd049a32dc659824b0676182c05987810eaa32d40f081d71936327c2fa84f720263d843db8047108a395465547559fda32b405e824b091a13cc3aa89410272326a3c0ccb303be078c64d8525196a13d44a0475589ea06ec05e824d04963fb4305833b195a1b9609986998f6e211412b469583a6059464f4691996630540b181d3193d19460b08c9f03a618360a88c9a87833c74653425789fa109a05cc25304ae075405c8c9e84af094c0dd8ca905ca095c03a827b193e32dc653814d0d6203541a08305100a20047c288250f720f0464e87570c1913ee3bf8f7500c5095e6148151185232a43098c9f04ae0dce0198ca084af0744075825317f6018a05cc1db03c6327465a807704ae30a405c84fb1941095e248827b196e329c16c86b101aa0dcc50240b9817232da127c33b016602f412590b5049e3294650807905be193c27d82571851193e1a08ca888ef11dc3fa8079001e3294214860b1925184e65b85f5985209e465483410bea32e461480cf037632840198f0b00ca32743bf878103ba3dd441b8cb5231a04b427884fd09ea004c6568cb30c5610dc8cd8cab195e38c465842b985723272306c1dd196917d661480cf0bea32740ee80b904f232a41a08ca9196a1d5c06781bb1f2220b41e045f5995202e44ff85c08be31ac418245c181de01dc0dd83411bed02e605f80b3017a02e4614809f05be0b946528ca9042635cc0ef81db03c6327c64d8c9d01d632d40a58ca1006609c40328f0b0efe1e1c19d8f751156094446f8e0f0c1613d46568cb3086e476c155864e85e3017c06188cd05ea0bac6528ca3194e01e41068bf701a20bc46d444c185c6099423e849b092a1a6c65a8cb1195e034c2608599096113fe30791c9084d13ee0ea81e3193e37e465a4257847e1fea011c213194a328401184fb0c56095c2fa8cac89f7084c6528ca109e200a4011845f195a13f427b8cb51966127c0548b0318f2039a27cc213194a3284278802900460b7c65c844b015232d427e8cad08eb18ac22fc49d2161112e16f8cb905a6329c12b8b0286f7125c65a42af81c609ec174824d1ec232dc0238b7d008e476c6508c9b00ea327c13d814d04de25120d1c0e5055d05de24080330f2a1e2442f877f108e20ec069817719721abc30784b103463e6c6578497196a165434a4177817e120401987950f12217c3bf8831213620ec06982e90932127c6578cb507b63e6c8ba84fd09f2182c309860d09e2326c1bd84ad08be05da1bdc60b017e00cc3ca877f1062426c17486b502ef2fa45f6813d23864534074834b193a05ec65481c70aba0dec1bf817720de112a1f9c0d302c2473a1dec48501ae170c1de87d910be12c41f5c6af196d0ef606b85c31bf50bfe13d825987d6329a078c227195229d430582591946049c0788ca704f644e4649801d0ca103c624082ff00ea327c02c80f110b602a4180ccb5196e16f449c42ff8c1609646518075193e035c0df805701c6329c70b8ca500e2324a12cc957041208d407887ea844f32c40f8826f196d07c602b8075193e06fc0a6848101ae089c6518341083203c442082590f6a3e1441688190fa626641ba836f03ee07c4652832d0b7a1704109828b00ee1e7416b82e5194e32e413d91390c52182c6d78caf055b0f6c211428b83361f1475d881b056e0eec1de82e51bad096603a8c9f037e015c099812d09fa002c0758cb50f3a077416b82e5194e32e4071909281e301d464f80d7090205340df8be917da3bcc3ea8817026604b43dc81f703e20dbc27f84fb002603c42e083a303361f243e688b30e8232dc30685f10d6a164a113c3410412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x776656848101a6004403a80e518524194651861905c60ae20edc49700220bb44dc844283b3211465585c301a6063c6568057090239141eb82a90d5a1acc21184f31972182c65a865b182e32946548079038226cc3e7908e837724e465b418f8b86034c65b86b7043e12ca0b1c0d3195e117423f84aa8267127400880f385da26e2068c0d3194632b410488390fde217c03a8c9f07d6391205cc0cf02c6409a052c27b0c6500de65b8177194100c624280308047004416882d9004500c60df805301a6170c35789c30961008e4dc8ca6802332c40698023194600442418cb5006230a41c980b8806303446568bfd0046328c6588011090632d40f18ca903c2326c1a381d7193e077407580d30b86053c73040119962034c0118ca303762fb40998031193e00dc61480a5002232a40ef81db03c6326c64e80eb196a16f40a680f3196613d47628827025e063c17187b710be21dc44488e90956151c2a285a50cda29243808d0681e700dc61480d101e5004665880d3026600dc61480a50062327c0688cad0046328c02a81bb05c21e743ea80111936078465a85bd03ee10ec34a8cb28023008c65180551962034c05281bb05c220fc7e380d1195a0d1c11c8011087637dc0c8c14f1965029665880d301a232b40118ca300ee029464e81d903b6077464d8ca9196a2f8c27a8bfc806f00c464f8cb101a6008c651819100ee000c0058c9d03b2076c64d8ca90296396c01b41919962034c0998023194606ec65b826520ce0b8465481df03b6089c64d8c9d02d740e43bf8f75215500c665880d30046328c0dd803103a607546148c9b1e7232a2069c0d301ae01aa099c0d1195a32c40118ca3026630a403a8c9f087210ec65b8cab196618442e18cb9077a03446568cb10046328c02a81bb02d6064444988550956087e22d852a8323008c65182db0cb632920b5ccb1195e11741ec844d095504ce099802319460b84117822b1952089c328816a8267008c651819119661a4465b8265043e000c099419181a232b40118ca3037610dc65b8cab04ca064401a8cb9206e0ef603c807b194a093e32d8cae81a332c40118ca30902034464d81df03a632a464f82e101ae093c61489570ed60e4e1328cb6857309843b5424f996212040688c9b03b2327403b81bb0046328c02a81d3193e035c0ef8ca905c220fc7d181e1196a02fc05e8a0f0d5a0b1465984f3084e31d430586ab1971034665884810046328c02a81bb01a232cc1278c9f01ae0ae427e8cb503c607746548c9d01d60b841a38077107e37dc7d1814b18520b1621e8cb720e232aa15cccb1049e327c06b8481057232a40ed8c9d058a053463742c5858a32c41278c9f057232a40f18cb50b7a120406b806718520344659802319460b8c16d8cb9194a10f42138cab1f462164255865b08b90b16011895719450ae6658824f193e120406b802319460b844ab8be2849f32c42408023194600c40e881d703aa30a464e8cb51952034c27e88e481a332c42408023194613dc0688c9f006207440ea8c29193a32a406988e481a332c40dd80d70b86053c839814f0046328c809824f01a1089e0ea81df193e052c64d421f8046328c13280b9196a40e43bf8fc31eea31a465481df03b6326c64e84f501d645ca099c6910046328c02a81bb1ee201dc64e81d903b604ca0c8c26505c6143a05cc023194606ec0f081e303ae326c05c8ca8826710ac65440d1868e32a205cce63193d008e01180b9193e01d40e9860d185102e601180d10376079c05c8c2904f6053465b8ca7193603540ef81d903c232a464e8cb500ee32c424185bd0d6e020449289211df21d943a786ca81730584011c0d1043e3dd405c8ca704f632dc61480230bea04cc6548cb50f0a1f540c88799193d06460e980d9032102e65f3822680d7327c03a8c288047087c7ba806b01a206ec0ef81db049e326c0758cad017204bc65c802312dd089e10f88471eea01ac06881bb044e20144038fc30faa04cc6148075193e32dc65081f7072632b415c82a3194a0df43c1860b05890e4e03a8c9f049e32a41c98cb50b7a32c21c9c1e103ba326c07580628573034465b807505f6087c423806b17d60ae4305862b058b1fdc65c80b91936077c0f08ca9196a1d5c24882d90d350ae605f80bd04a20df401482c5216210ec21c85150c02318c4a94227844e0bec14280d0844f087c7ba806b016201d464f8cb71942086465c8227194a1e0c6568057049e32a432d8caf00f6121c4d9424f8376077c0ed81e3193603ac7068cb4843f01ac06880b10efe20040998c2900ea09ec64f8ca71942087c1be8ca5044f0b4c15190ac843f02c40688cb704f6329c03a8c9f01aa086465c860b0c5618a465687f711ce38146548ca503be076c0f18daf1936327465a8caf09fa31ea10cc2d90be104ce0588393194101ae0998c2901623284019806b0efe04cc6508cb70bea32d46148033067602c47ba8191193e1efc719419183a6074464d87b9193905ae0ea81df03b6327c15c8c9a82670344122833b016209ec0b58c9b196e06ec0c884f102661ed440c83750fda32cc4c586410c7a26344c4843d2115064665380f1193a077465a898309fa13d45fe8cac81e332843dc87b510321fb4659843b087a32b46588cab23b60f5c07883bc82d7034419c8245067601d464f827b194e) (ReplayFast.packedGroup 6 0x88e2418cb081e3056c65c80fb193a071c0528ca300aa01dc04f80f106a23f743ce883f1e7e220c7d183b509e2088c656861908520054834422389e203ec64e81c70a3a144465a8cb30eae088a1dac0fb193a01dc04f81c7014a328c02a83511fba221c1da8cb50966143e3088cb689671d5c04f869c876b0294651805501f6327403b809f038e0d4441f8fa31fba3cfc01383b5195a186419f82399f7a08e21a8c0fb0922123c2458cb5195a32bc782919a81e30044078871b0e3a0502078c0fd17d6179437640a581fa2fac05283510dda17940ad8025049a03c4656805701f63274052834b1952071c07e8beb06a21bb419d8077013e12cc65c8cb109023f7441687e90cb23292259c1c700ee113e04f82ff99620afe247825305fe30a4539877081e303ec64e80a5069632a40e380fd17d60d443768137067601dc04f80270c4a117c8cd90b1197232bc23e849b196232d4069855d0eae24b480e40a581fa00945f58251014a32b406ac6250c5a1bb2052cbeb01fa0094128845d1972092c07d8c9d013e106407880a51852056c06a81c9196a125c6578cb10a1e0e2a0adc0d3196103565f5845d014a30a465c848f04a6182c03b8770814b32e424780570832094c03b8075014a327c6538cb7037a03547ee8f7b043103c65f580fd004a094422e8cb9049603c461482ff196103c60108011018603145f580fd004a094422e8cb9091e092c129860b01f6327403b809f0ee2008400880c3039206f465a8c9f182630841c5409f804a2fac168844f057e32e404f825101e2326c07e845c81e30b440108011057e32e4012844f013e094435380c30496056c65680ab01d203c40388c2902a20044707812f196a13c427b85b31966172c031428b8022413c0968135196a13c427b85b31966172c1e040f185a2004415f8cb9004a113c04f82510d4e182c0ad8cad015e1edc4228257084e41d465a409f857e32e40ad8cad089e02bc074801117d60cec04f860b0c461a9c22e913501fa326c2da8cb50d32413a04fc33b057e32e422780ab013e0b44074802517d6093412984b3194e0b4c16b8ca5195219641a5834d0dda326c07f8c9d051630a403a8c9f196e0534078428b82a20a2a259c27b194230a40098cb0857f056c656844f015e027c16880250d160b9416f82d91952329465384b3195e0f6c287834b19360afc126827b185232dc0a8860f13390afe0ae82450cee0afa287ccad04a2092c3058253014a32844a68c2889670b9465482d100220f4416f8ca50cba0b6465382e519521a2c0ad844f013e0b440128beb06760d2c1a686ed193603fc64e862f049a094c13d8ca1185200cc0a88f0a82b7113c5f584b3195e130465c82e502b632a2260c027004a25bc31586570a1d056e1688021002212cc65784950186444c16c8ca7196212cc6578495004230c4011844f015e02ac04f80e906760d2c64d815b025a14ac3db83eb08b6445a259c44f0156027c16880e9004a1124259833b0a8e32a41a584c11936164c65c82df05b232946538f0d0cfa32840ae824d055e094c614815100663e3c09645939936009c315845f099629440804547889e009c5f582e505ba32e4652862b0cb2143e89a845e89830ddc259833b089e02ac074834b193613046148075193e053409687af1ebe143c24e849b197232d416f817b194a15161c68c9c8a1f0b440108011139e030a260ccb1015612cc227834b19360cec0748151025a3bcc3c28373045512ce224844f05a2009c00d8021004a2fac128824b12de17940ae862d04a632e42cb867b196e0b6465382ab04f61bb46588ca118523adc0198d9d082e32aa23bc1351dea45d222ec62322b5113e65182db194a0b846548477071a009c010801b08ba0b8c65c802517d619642278cb513b2132c791851f0201113e65182db194a0b8c65c865b195e0b846548477071a32741bb82d5194e0044168845d137230a40108c31193e32c405780e90aba05ec3de87c31f86213c228844f00120f6c60d8cad086e02e46594477994600441708ca905b63db4652445d99460b8465482d100220f3c1718cb9093232bc24e8cad07b6127c65a82db194a0b8465480af01d20ddc1c68c9d02f61ef47d1895a889b059c659441f890a32bc22e816307b2113220ec61105c6099411987ef10be20bc260437580a601544b48c9a85171944096401385ee00cc12980d3002232dc145806920ca1dfc3c280e5062220ec7ba87d5193e05841ba8c9b00c6004c20f86aa86eb327c0b080d300220dd465481c107e63af40fb8cb5196616dc28685b286eb0d2c8894063993e06fc0318b6302590dbe0e58fc300a6034c4cc8ca50efe20ec09380110016004c00280ef11260b8416b8ca3194e1074614841f19260df41298ca1196e0a2c19d9065007a039464f428b893a05dc656403d8f0a205c3ea877f104a072c0a5803d07e60dd41b781f70aea0cb4145441f8c1618ac46b8cac883b084c157422f8396014c069814b06e608ac3bf8fc310763dd48c6812d09e2002c009822719724624656848111ae26643058c93194908ae0699026844f1214172883e843f09748b841dd995a29cc65683d70902108c7d1885907d623a20edccab195a0f5c240805701a6004424b81db1972077464f844300b2038c4dc906520d60bac6518ca5195218640e091d91331)) (q (ReplayFast.packedGroup 6 0x20c64d809f01d205cc09781a3104d05ce041860c826b027419d808319360094060825101430d0c651409d8106326c029809f01d2027423e849b092a127465a8caf196232e40e6807b01a61e847e0885f09ea32cc21b8cab196e1abc74a409d81060274779878503b230a40508ca3026a329c10f8c15086e05cc655421f97ce25ea0bccbeb090a130465c413597d604d44ff8179196102860ec8c29013a3bcc3c287b51e7e027c0ca821f194e028409a41d9813a1edc42f8075087210ec64f8cb1195632cc2e1816303b2329c09a813310e9087e04f8393000f001c034419584ba087c003c007046102760418c9b004e00445f5826519520a4c04e80ad039a06fc0e28135196a327c64e8ca700ea03fc61481951946097415690b1046e06b460980a5814a32e2156c083193603a4278850b182a04c211bc135194e027c013801117d642c430581ad046e32e43f786b310be2eba0cac09d05ea0652149c083193603a409681910c2509960418c9b013e03a401381cb034204b427890b10c1606446148c15029610dc64f8cab196232dc232803501a604d40e48ca719461adc13b862b206e1b1448882451235072613281a71d7d064603a843b0322327a09ac0831936014c04f80e9004e072417482eb05ce328c6548ca5039601e409a815b107d07260418c9b013e03a40108011018626e406280e51852327c0a581bf025a37dc0d1cef3000617ca0cac0210022030c0418c9b01d2009c0128beb039a06fc0e28cb5193e327403a81951852035412690b104a613c42858c15239a40e20bcc47f1972130465740d98106036209acf851f8e04d485f86c881f70bdc31580fa82e705e465b40fb84a242c419d84f11b09020e041817319720bb465382f71946096c17c8ca905e63294252808302e632e417b8ca301f6327417c8ca905e632941c0820d013e151a0b9c08302e6329c17582e705d232a46528ca303461f9c0e4860b067e1b220e4c1a30fce020c0b98ca705d2328c1758ca905ce32940e48cad067e238a0e4c08302e6329c1748ca301f632741758ca905ce32941c083970182009c8588f05196a32dc3ab86111611068e07d8c9d010605cc65382eb19520b9c652838105d2328c106809f0a4105ce07d8c9d010605cc65182f519520bbc6528381138e2f9c3fe8ca082e727fc0b98be70c4232da0b9c083018202d407d8c9d013e008404e80ad039206f40e38cb5193e32a4054807518620bd465c8c29194e328c12e8173178a32b20b9c011014b0bc465b4083804200440528ca3055a030c06281731972020c6578293193e068c65382b90a0e32da15cc02100220ab40618293193e304c0b98cb90346329c3598485018a029465180fb193a01dc15c861e852705cc65c89ff05250ae60b98cb9014a143c651429381f632740de80a5194605cc65c850f014a328c02a80fb193a01dc04f802100220ab406180c51fba221c0b98cb90cfe1a5a0bdc075178a30a2041c1731972122c0108011055a030c062808319520294651805501f6327403b809f01d20a4c65682b9026e3c141e98cb506ee07247ae817a85730a4c65681731972122c1a7802100220ab406180c5010632a40528ca301f6327404f80e9004e42c430583d917c90a4e0b98cb9014a328c30c844c82e70d3c0108011055a030c062808319520294651805501f6327403b80fd013e009c5f58451195e121c15c852b0dda19641e88ca5067604dc10687e50fce3f1c7d58849107e0a4c0b983508573004404182b91951121e5f5801101fa020c6548451195e182c0d6844d1959114632b82b90dd911361a7802100220ab406180c5014a328c07d8c9d013e121c8cc81bd193e01d43b58c2887b3015403b81c91d7e1e7419d8f6f07a60ddc0bd43518bca114422f83db19590d3e15680a51946147c65b42b9869e0f42156c15b08fa029465180fb193a027c15681c9037a32d464f849f093601d465c8cad1852186415c42ad88fa02dc0528ca300aa03ec64e8077013e3f7441f87a11e7e221c7d1884f01e232e41568495195a18641a880151072094c3ad8ca7203e1a5a1a8c47d08450ab607d8c9d00ee027c23e80a5194601543d0884f01e232bc65c847d00ee027c02a87a1109e20fc7e18fa306a2157465a849b195a1864156435188fa11441ed83d9195a32ac21c8437185232dc2268265207103c623e849d093e12646568cb506a232ba041c0a51946015407d8c9d00ee027c0e380f102b6020c23e849d093e12643d08cad196a32bc42783518aba0f6c228408381e2056c07d8c9d038e0294651807701fa027c0088beb0106182c0d68cad196e147c2c98ca506a2196c65a8caf091a15743bb4593813e08341c08e070a8f1f9c290cfab0525147e008825f04ca329c4dc8c2886a3196428f86ec8107009c078835102b603ec64e80a5194603f4295805500222fac28f86ed0cb2020a28fc51f0b690d46078815b01f6327403b809f038e02946518055004e03f429587a1109e0d447b780e917d632d42a38caf0aba05ec1c08ca50cb21bb422883db195a148422f4547993a015432d808381063292295cbeb0a5632d42468489195a32bc22f865718a514ae1da84b38d7e32b21dac51d08bd0d46078815b01f632740e380a51946015403b80fd013e2fac3ce8223196a32c4240847f195a32bc28e81ad2335) (ReplayFast.packedGroup 6 0x940088beb02b6036401b8cb908ba0ef424f825101860cec7e081cb19522944884403781b232c40508cb502b600c46568083193603a401280f11852019c64f80370c16109c42088451de61e240c8824b0676054409841918106326c129812982a240e201bc0f1185200c46568021004a0934129838b006e308206cccb1014232d40ad8031195a020c64d809f004a13c427b8cb301b204a40c88cb901e230a40a58c9f0b9604d4657807b0ef20afc305824c8323020c64d80d9025204ac0508cb502b600c46568053013e03a41de849f0f3a3bcc14540d99962056c0358c9d01fe020c64d809f01d200945f580d9185201d464f81bf01e232e422e83bd04a20cec6fb40f1806232b40418025196e0abc0368ca681b300c46568083193613dc65984f11962028465a815b013e03a401280f101b206fc64f8191016e028465a85cb002208120c8c4f1006232b40418c9b09ee32cc0bc8cb90042308412c4179893e31e209ac4971dbd03c60508cb5004e004403d8003195e409c24b84590f1216b422d885f20c103660298df70f423ca419d88450012094430588d6814301ac64e80ff006232b40418c9b004a2fac27e80a11946036417a80f106760944125845d04a632e409a8be7194e09ec6508cb7185200cc0a884fe826b01ac64e80d901e20cec01280a119460bd41288beb01fe11741588ca500f232e4125808319360734018844f195903c60508ca301b20bd40418c9b039a00c465684fd00d6327407f809f01d200945f5904f0f6e21140ad8fc100f201ec0078ca5195e10a430582510cba0d3437640d982b632a40188cad01d2020c64d80d9209e1edc4228f850142328c0e684fd00a6027c0128fc11332003c652842905de182c1de82511972194c3ab892a814304d40188cad014232e430c80831936073427e809f01d2056c5f08fc0814302846538083193607340188cad09fa01ac64e809f01d20044176815b077a3f04078833b068e327c65480e5079205f40fe40f182b6020c64d81cd006232b427e809f01d2055a050c083193607340188cad09fa027c0748be7014230a403a8c9f01e232e41de8157829a209a080c2c5196503c65f38083193607340188cad09fa027c30c875b013902865f380831936027c0e68da6813b0a248cb842880d700c465680831936014c04f8077038a01ac653809d17ce182c050903d196902860358ca702ae00840088be701e2030c04181690202132c884406b814232e40358ca30106326c0e2809f00220bb40ad80f11372369c61440f1814232e40418c9b038a01dc0188cad00a6027c23e8499093e1e846578cb5108a0f6c27e8420813b020c64d806b19460d0c0188cad0d7e329c04e8ca917ce028465c80831936071403b8031195a027c07480111f8213c427e84f7196a32cc24f8c170cee16cc2e486ca813b055c5f380a1197201ac65180831936071403b8031195a014c04f80210022027480388e5109213c427e8cb501e205ce88480c282af2f9c0508cb900d6328c0418c9b006232b417c82f3195232941a386bf02ad02860ad8083193601ac6518343006232b424780831936071404f807700a61e844228fdd1e7e01ac6518619047101ae0ad809d0106326c03582ef05ea0ba46528ca9194e0d040ab406b814232e403b80831936071404f806b006232b401282ff0499028603b80831936071404f805300d602743ce8ef3006232b4074802505ee094419d80a0813b00c4259406b82d200c4656808300420094008809d05ea056c0b98ca702f2092c19d8101099601ac23e848d0186442465a406b8106326c0e28077013e03a46fb8f93029a01aa0bcccb1048a02740ad860b0106326c0e28077006232b4029809f09020afc3d08cb9108a095c74e8cb482e7056c0418c9b038a01dc0188cad013e009465881730f4a0afc13d8ca11972004c614417380ee020c64d81c5013e02740ad8053006232b465884810f3a3bcc0748011067628743c6904f09ee327c65a8cb301ca058e2e5820482af00c46568083193601dc0e280e9013e3f0427b8cb309fa32d402990071ebe1dcc1c0818902ae42cc64f409d995200c465686bf010600c40b4809d02b6326c0e28077195a014c04f80e90f3a3bcc06c80a1a09e32d424f828a813b2ad431786eb020100c60418c9b00a602845f58031013a328c0b18c9d038a027c03b815b1fba221c65b862b1972182c155869682c703fc06a413581060d0c64d409d8106326c1a1809c814302740418c9b196211fc6578179014100c66588027026a42c4265809d0676020c64d809f00422fac0d18cb50a16146c0188c29182a058c05681bf0396071464f8ca9193a30c465386ed0fe2175c6528c291966034c5f48bed196e111c8d586b704ee0fc43c387891ef622ac42f8303096212b433a82a5054616fc419889b0e4a17f432a4163804e04d485881a3196a142c04180311852305406984f11936027c074812f02e623b47798caf0f0a05e481c8393194500c601381352162068c65a850b196613c40418c9b013e03a403a84390322327c65b8cab037e170c018812f19721edc099885f194e063c0b141a381a6009c09a90b1099613c40418c9b00a6027c0748589039a120c0b98c2900ea10ec0c88c9f196e32cc293804b104e270c47485bb0e2e248c320892e82e7009c09a90b109e2))) (q (q (ReplayFast.packedGroup 6 0x34665b8011014e329c0b889b908fa09ec651825300ea327c0688cb90266127c6568cb50c2e070c8cc40d1996e00440538ca702e226e423e827b19460154650825300ea327c308884b1f8e05fc41f81c3196a265424d8cb101a232ca0bfccb719461844345807b124632bc24a863282e3029c653827b1946094c65b8075193e0b4417682eb05ce32e46548ca50c2207044ff875e814f029c658403d807a05fa053c25300ea327c0538ca302e2326c0df814d03b2068c65641d9996e1adc5f38075193e07640fb87d30fae3e147bd8e0511ce0c1c10c8ca519520a8465c82130f060c743c68c9c83b301d464f85c317f9068e03a8c9f02e2326c0a681bf19422f9c1298cb700b201b40f88cb91952068c2de8cb500e202a20d1c48103ee440449c417180ea327c0538ca3196e1adc12980210022050c09d8bdb069632a416b88e70346202c656885f090224e2053ccb70d6e094c03a8c9f0042004416a80a71936050c0a78cad031e202c42f88e902e232d20c7cbe70609053e16a84810c2e24e442c8fa31f8e3f62053c2d517ce094c65b8075193e06fc0538cad09022f42053c1d904a62ff40538075193e06fc16a8055196e1adc5f38059141e32d44a3814f090a11fc65c8caf0152063c65490c110b9053e16a80551c39029e03a8c9f037e0b5402a8be7196e01ec053800d195e0f9c24a843b1966053c49c885913863f1c27890bb0465076603a8c9f037e32dc00885b70b7a170c65a8cb303b201ec0538caf092e16b4278850b11ba32b20ecc075193e170c65981bf05aa015465b86b717ce094c21d8305195a3ecc40040f3893203ca076cc9f0022070c0de8cb5193a125c07685ac8347327c0698021002204f4288851d196632d40258165090624144818f54828701d464f80210b7a170c0a140e98902417a041c075193e120424f8300800f32b465182d501a611f43a58cb90932127c6578cb5000e255c8cc4007804200440e181cd193e326c03a8083185245d442188451e7e1e240748006832332e424c8caf093e32d403d805701a611f41098ca1194a0b4c0c88fdd20220a320c8c17b14ad005e65386b717ce1274362819104263284652826b002d064624a8caf00f6126c65a849d19721adc23e8251049a094c0bd89251e6105ee0e681cf17b105ce0b18cb50906034c650803302ae127424a8cb9195e32dc13886af00d236743c48cab10be12c42dc8b0682c7126c0ab81631966126c02e80510022329c0b990b10a3a326c60a821f1f8605ec061818b820232da0bdc0d305ea0bbc17b8ca9194a32e40e58079044d05ce069802907aa0f7c1f38cab195e11fc0b98253227232e4359885682e70f7c655803507ce32bc6ce86b7196d058e24d84370a1632ac8cd8035195e32dc0ab8ca704ee1adc6ce41578022004c832403d86ee062a009c0e5193e0584650803301ca327c65880c5004200f473a837d04a6004c652806519722c0c3c483eb1936217c474810d196900f665b8cb101ca327c19d8ca1018a008413890390f0a1f5440b803d19361fb41f98143996604c68068cb4807b03146588ca104e240e43bf8f7501ca327c19d803316061ee46528c9d007a324c1098ca9061a0c72080cca704ee02e43c2881700c202d40b38bf506761fb205ccca10066031405c8069193e09a40728ca681ff008400884f109ee326c1a5814281e3097416a8be7004200447e18fc72072065460a80e9867604ea06cc25d17ce118a050cc9b039610aa04fc1672071020e0108011054d019e0108011027a04ec28e833b196a1d5c6c888eb00630ddc01840378cfa0b3a018c187193900860188cad0d7e32c40788cb9077a056c06c80831936027c0748021193e06fc0ab4021806232b401b8ca3004203c465c80a1196a4574653806700ea30a44ab8e5c80cf03c465c80371946028465a802100ce327c03a915d18520974653406781e232e41de815b01b200dc6518031195a020c64d8053013e03a40df8067104e20fc614814f1f460402078c15b01b200c465680831936006c07f8ca7196204c412980f1193e019c84c8c2881e304c412980f101fe329c06c80371946027c0188cad0c32039418d8c750d5a18544214131806232b401b8ca30c32056c06c80831936027c04e81bf02f6327a07fc031195a00dc651861902b603640418c9b013e1d6c04e81bf193e01d46148743196103c606c8037194600c465680831936027c0ad80f1197218645f18ca905d6329c5ef8cb081e3036401b8ca30106326c04f80e905f20bcc6548ca503960d1c83c40d982b600c46568083193613dc65984f1006e328c0508cb5013e03640df8c9f00ea05e46148cb904c22f1206cc083193600dc6518343006232b40418c9b09ee32cc27880a1196a027c07480d919720ef40bc83c11bed036606c8037194600c465680831936014c04f861901e220fc7d18fc7047103c60508cb50042004403d8caf092e05ca06cc0a1196a004406085b4806f028465a803705de329403c809f05d2329c5f3808319360bd465481cb018203a400880d9193e41d40ab40d9806e020c64d80c1014232d40188cad01b213c427b8c791965036603a8c29006e0ba46538be70106326c17a8ca903960bbc6528079016a028465a809f01d20044413806b82c6305201bc0a1196a01ac64e80ff0106326c04f80e90042) (ReplayFast.packedGroup 6 0x2f9c24089570ed50016002800f05de32941688be7000e30a4650803304d20a8c8168068800b32c402e800f17ce0bec0038c2900a2004465b82770d6e030c23e8023002e32b40368cb90322127c24c8251196a32bc19d817b00f6001464d834b010232a2002c4fd08ee45d400280a6804732dc01184311959008e305847d000e30a400786b7002201b465c849f093232d46578f9b1f46216449c88e90b6e081464f400f994e32dc0038c29001e182c49e8083001e00443088617197232b417690e0801f003c0038c290046016c64d81511211008e007805d00b63fcc007805d000e30a4651805b193605441a188fc801f001c6148279001e32e40038c29002200c40238ca30c660b8c011906b018632940ad82eb1c0e32a43f5882b00ce326c0e5834713fe0722023c031002241942188cad008e3282053c8450f121e52018c007185200c4041cca302ae32840238cad02e632c203acf270499011e0038c2902ee32c2018c00f1972001c614801105c6008c83580c3194a056c1758e0719521fac7b1882b0efe00c4656848f0ed500c60038c29207201a401a8067195610dc60a402385c6001c614847d02b61dac6568cb10d5e10741048ca0801f001c614801105da32c406180d3093a12646568caf127a0dcc0d44007802201640118cb9014e003c0038ca705da04cc35280c2800f32c400780a70c1600c46568023197232dc02c801109021adc00382f7018612640418caf10b20f6c8ec400f996e038c6538275014e008c65c80ed194618a43118cb701c6329c65886b7006232b4240860b00ea327c0088beb001e326c0a1893910b221747d18f7b084e239c2788b891951003e0768ca3196e038c6538cb10d6e00c46568481018a029c305805700ea327c02c8021037e053c49c885910ba21547d18f7b084603a421388e7001e0f6c6558ca9112632bc02384f9228d053e0538023197232c40718ca7018a182c0188cad196e01d464f85b70b7a32d40a782d71ca232a20a7c1bf0902015c0a7883b1126003c211414f8d6e3eda076c031195a32dc658848101c6329c06280b7016a029c3058075193e147c16a8171029d029e0188cad196e01d464f80ed1946185c05380b5016e0314071851f194e32c40a782d5090205c60a18ddb2331029e0188cad196e03b46518617004632e403a8c9f00b200440538007194e0bb40798cb1018632bc240849f07b632d42118ecf11d1001e6518031196e0164008825f02e2030c0038cb082e332dc12f8031195a185c0118cb900ea327c17982f9194a32a47038eff11cd029e0188cad196e03b46518617014e1ab40998ca704be28d2099c0231972029c176831a81db00c465680231972029c65b8075193e016400882f7231e324c89c8bdb194a328407680c3196222c409986ad0d6e0c5a099c075193e008c65c8cb1093e32d40698079006232b402b80a7141e0b4c8a58ca681db01e40188cad00ae32dc06280e3194e32c416982a304d6120471d4031804632e40998ca7006232c403a8943193d03465098c9a8063008c65c8133194e127465b8075193e016400880c305a20bdc17982f919463294654825f041a00c430582331f8e20143fb88e6806301d464f802319720be465481c105e6329403c8133194e32dc17b8ca304be01541688be719621adc473880510023f1c44987e508fe120c1a38caf196a326c1f383b48047328465b80230c1e32b43088ca30c16029c01880b50c0a0932018ccb7014e008c305860f195a32c4357848501a618446518c93194a0b7c03a8c9f002210e421d8cab1966170c258841f10ba12547bd9065194e09ac1518302804732c40118cb3006232b465b806d194e1abc0698075193e10f465580e903ba3e8c65a885903b60342011c171124600c46568cb70d5e034c247805700ea327c722885910be3e8c211842707b613c427984f7195e32d464d80ed092e008c3d04171806232b465b806d194e038c35780d3091e1a2c03a8c9f002218cc8328171195610f46598e4510b23e8c211842707b613cc1bd8cae82e300c4656868b0c6632dc008806d194e038c83286af01a601d464f80e903ba3e8c65a8859092e034674a8cae806300c42188031196e32c43578075193e126c65a85bd01a22ef421d804a81a31a2c0188cb100ea327c24d8cb50b7a2d1c77c876523a100c665b80310eaa00c400880e320ca0c9c6514031802200c465180d1194e038c83240d1814e00c4651883d00ea327c0688ca9038232c42428cb70d620bec34580a719621b14488890f1e61034665b86b105f61a2c0538075193e0bd41258cb10d8a2f6c1ba848512223cc2018ccb700ea327c0188cb502e232a40bf8ca70d620344473417f806232d403a8c9f0386124401180590022038c8358ca502b61d7a0b8c491196e01d464f80110d9e329c17589b8806332dc0118075193e00c405681c1037a32a464e82ab0c4d00c665b80230062329c358818f01a320147e3884b194100c601180590022038c83589b9194a0bac654833f1c0e1fac4158021002200c2053c15b014d00c685180310775029e0538ca7194209ec651820901c6094c65b8075193e0164010801102e226e423e80d101560b8c17082db196232e46548ca5026603cc24f8bf7195a32bc65a83db0b7a108c420884311063cfc11a833b1262168c2ae82b11939)) (q (ReplayFast.packedGroup 6 0x293c27880ff09fa32cc0bc8cb4801b00140038c290012326c06281288017000c16b8ca905a6329416c8cb905aa328c05780ab0012326c00280c5016e001c6148beb0c561e0c1a6828f02a213c44bd8a4f0efd000e00180ad0012326c00280c5000e30a465889d30d7e32b40038c290906121465a8cb90c56058a001c0b10012326c0038c2902a2002c00a877f1f9a002464d81c5193a003400b8ca30006004c653802119420a346528213189a0c740f9803680170034001800f0009000e0048c9b000a031405a80071852004403c80770146000c0058ca5193a01941c6877f1eea414c09640178012326c1938ca10412005c3bf8f63068608c200bcca1000e30a401983270045005600280c5000e11a2009c009193600140728c9f037e003e062800718520144815400d8012326c00280c5000e30a465481cb001e329c0728c9f0296003465183930c6d00360048c9b000e30a4002800f194e039464f814b001a32a40628ca10066004c4788065001613ea009c0071852328401980050012326c0728c9f029632c40e580c500a2094c85a8ca513323f0c115400f800e30a400782691941003e0038c2906e6002464d8ca90396001c6148051000a03147ca8ca11952001c6148009193605440038c290016002464d81cb000a03141a08016801b32a40068ca3001e0054655807b195e0014650800b00060cec0048c9b039603140038c290026329c0738017182a00c43bf8f75034213c421b8cad209e32d42e581348063001c6148269004700140628068802f04b47a491a08027002464d8005000e30a40728013193e09140a5826d11f50056007800b00060cec0048c9b0396001406280071852005465380e5193e052c6479026802b003c03b8c9d00160cec0048c9b039600140038c290042004400a8c13193e052c0968ff70f6a0624416803c802b0cec0048c9b000e30a400a8f7502a204b200ac00718521dfc1398034801f32c40048c9b0396001c614833b001e3e4c653400f800a001c614800919360cec0728013193e0914117400d801208a41a94009800a001c614800901ca327c0b08047002a3d8c0028081018a001c6148beb002e0cec38f80231946003c12987e5194a00341718cb90cb21bb40d28519195900360118ca3002a3d8c00b833b001e094c3f28ca5000a002401880810e3e011c0728c9f018a001c6148051046200344498355037a1512007c0231946001c6148261001d011e65880810902120c5098cac801f008c6518017067600547b180050012039464f8cb1018a001c6148051001e23ec3f28fc3194a00c40238ca903820b841138893197211fc12740478102001400480e5193e0e348b181af225615448aa40318046328c00a8f63002e0cec0028ca101b63cb46544023800e30a40028009002e004c1228ca104da24fa00bc011004204ea00ac0050012039464f8081018a001c614802100222fac3bf80151946004c38d80231966142479380310f4a29fc00b4031800a002465880e5193e02040118cb30a1a32d42de801519461f3c0628007185205845ed81f6804700140038c290efe02e200ac77f000e30a4130800f800a00240728c9f018a001c6148161207100260408009195a147465a85111966001c6148ca7001e328c07888591962120c2dc81ba8013329c0078ca305aa001c614825d010213c4004877f10763d8c4ab8233002a1092004c021002204ec0038c29194e003c651825d010213c400280c50676002465a850d00cd002616a800718520974002848d0046070c64f8c130f2a065400481ab0fdd008e00280c50045003e653808109e20014062800718520144010801102760d2c65482d704e600c4656800f0efe25ec2388161196a327c246817b182642240018794801f00c465680071852329c0088021027609cc1a58ca905ae02042788005018a014441d8cb7001e0404659900d196a12340bd8e72801f0044010813b01021c7c27880071852182c122800f02622522018c007185202040028beb0a22146465980d50315005e1299038801f123441d8426800b00840088017195a011c002849b196a073464d813d008e005c6568005093632d40e6806d193500160238007185200440188c9b039a06fc65a8c9f00d6005c65680071852001465180470062326c0e58ca90022017c4668ca5001e1dfc7b18224806300c4040c021002204f2007c0071852003c0028ca304ba2f9c81c4067813e32ca018c0671952011c0188017195a017c0038c29001e0014651825d002201b464d81cd196a02a4052406d996200c400b8cad000a328c00780071852144428e8cb3196a16e407888590375019e0238017195a072c0e780d0808f019c6528031002e32b402f800f000a328c16a8007185209745f380510022011c41f807b195e125406182f3197201b430581a680db0014651850f1245019e018800f000a328c16a800718522f9c0288079107e011e0038c29001e0014651825d19623f0c01a8cab002e32b421b80f0806b00d43ca40319962088c65a800f000a328c16a8be7000e30a412e8047006202846548017195a017c24280a9197100c60188017195a142c6588007185202b400b8cad001e0014651847f195e03648cd4047802e32b40108011027a1474018c2231969008e4ab809c802f32c4007800519460b540038c2904ba) (q (ReplayFast.packedGroup 6 0x9407a80f7006634fc029827503e617342ea8db30b52169c06d8d5704220f3c61080c501c233146d18d9f189e0b5c0e5802f04e202bc6d6403387620a841d6854f000633b400c80fb01b61d243a981f3023a03d42e685a70b5208441d483cf0326009482d8d5701c2308403b8275098616dc3a8814b0066016c02880af8f56366202dc6ab030605aa019c0c50ea2112401984a90d56196410440338892064c03b803319e2330467a8cdb19be0e0c0298e22806700cc057810f00b6118487988ce80b739ec16b8e5e80a3395c6468ea11d323a7c13b8051039100ce0c9805b08fe00ca0c9c1c7038a35b2019cd87192a3aa40e2848b0065060e3a681ad0d55016e03b8033192a312463b8c9708c2014c35b84ae806701dc028802f04e2397c75382771e65000e134854f07620eb43a98749024209ac2d485a70066147411c8d230baa015c1d483b10306340c02d82a101b607f47748211079e34b406280e51876064c00184811a3200bc0e382d704e23b5c1448d2684730ea41d883ad01f6079c11c40fb8ea61d242ea403387520ec413585a90a9e1d4c3a480331e5a03760fe85d480670ea41d8826b0b52060c2d383ad024209a42a784f10ea61d2415085d503ce07f406280e101ba03940c982391a0633f468c8c3b000603ec0178d13068e09746c28f75006508e611c8279020a092a13ccaa512c63c6c550423984f208e44b040fb8e9a340c67e8d191a5a30ec00181c700a60b5c01782711a4e0a247208ed7119e34d4240878f1a463e1428a83e701f50a2622d846b1b32347a138c46104e109e60828107153909d626187a884e311fc76b426b8a9e0992134c54f07620eb43a481eb8e2209620f4c3b323ad00e612c873315720e6401c8b41164e268c76c8927131e15ac0b784b904463c6c20d886110d607a40f5887910361f3440885650ac245a40dd813b09120ee42338e00807309643998ab907321c041b5898511fe26044bb856b02de12e408584d7083621844358ebb10f2206c3e688110aca15842b391691c7a06ec09d85a10772119c01c80c91dad09963a987490b99097e37986f5154109664eb893506d627da12bc24f0cd608c2127ca37155a0d9c4c6424b8216260211cc23913c204244994239821604144bc42378122047211ac3b1075a1d348ea91a484671d243944231955226241b38a32845f44145a9422b98b62d52113c4bd0b3a1402112cb97177105e6338817882e70e8c0b942238ad6478210fc35b21c508663858ffa841b15ac23642098df647920ddc5790375081624082a881ab0ba406a41f784aa36520d7c723035d07ce26191ac83e319cc81a41dd8de620220edc3ab223d076679088c6839b19dc89d41c9890a43ba0e1c6ef1db506ee1d1838883631bf46bc41af8e02392a0d5c57307d106a62b58cd2834f1d9480541a58ae60fdc29e91b28347112462041a184523d5a0ccc59522c106560a48d4883230fc4709418f8e0618f433982c8829f1a340a7418b888e33942224047896a3b9c02341898cd21b0204fc66d013d061e379841a82ff346c393417b8ade05bc86841798aee405a034c6f300d105de1fb84b7020e34ea0b9c10b0af206620b8c5fb101e04ea0b5c71b0a51058e0e181c111dd056e1d2807f0af61ffc15d41578cca197c17986aa829f22e435c414ba3821b2a03cc0791fa1050e29480f50a4504ee190839b066504d62ba909480eb0d5c1ac82f500e904ce33c860882631344763412d8b723d0a054c6f50ae214fc08480a90dea15c408481b081531b7c20d40a78152029a094c50d233d0406082810913d103fe4a58d5d026e3072078cf2111e6207443d9103070d03b64e8839d13bd03ae1d2839f14b9039e3798768803b0074012811e81b702d47f740d98e6e45fa06ac27b0499034e41986d70bf1034607c8f72818f1d842a640b9873e12fc71e40b18b1e1f8a056c5c71df6157a055cb97178502a61318d0e814f343c130825518cd0296014829f05e638aa051c53d0591028633e829907520b3204fc4a70d71027682384010c11020e35182b481030fdc709407b8182199a036c4331ecd01ae36a86d10af2106a034c579020e106a032ce1b00ca15042a18b7680cf26ec5c140659c362e7470d853f16f5018e5ca85951755017e02f89bd134214c44d6405f80be43b44cd405f8a7a265a023c6e906ad00f605e824c806b2fbc5f88f4680671dfc0634031a34e30f2011c4051495008625e8562802f19f414c8664802b28342bc85751709004e5738ac11709004639a86f32235003e3448cf2801b1b9c1aa400b85f2308a004c97113220edc4bb40078d56126433240058cf60572001c0091936004c327800d194602c40048c9b000e30a40058c9f0296000c00280c500420044650803308960194652877f1eea003c07580628027003465180030012326c0028013194a112c6504013802632a405880091936001c614800b193e052c00280c5004200440078c9d06e63c2a009c005196202c40048c9b000e30a40058c9f0296000c05780ab018a0b941b98cb900ca1dfc1b78dd8801b000c010801105c20b6c6548ca5001a3274007c38d030d00360048c9b000a02c40038c290016327c0a580c502d5002e0588003000a039465382d719520b4c65282d919720b5465180af0156002464d80071852002c656800d0efe) (ReplayFast.packedGroup 6 0x374a18ec6a70d52030a01ac07f00690c6e26f878a862f130c17c430b86120c340614307816a3b4a182c1d3028106ce8a681b2860708f4015430184fe26e4140405980b23b72032c05900c903c602c80f0829701640a542ff80b20c2a068c05901a10be602c85e681ff016407f408380b2020a005c05900150af602c82bc85eb01641e142f180b2461a04ec0590139076e02c81da85df01648a342e380b230e216fc05908010b7602c8d7283f701640fd40c380b2030a015c05900550b6e02c8eb685b31bf41d7879085af191c39f83f705aa1b4c36a889f1ce106962bb83f7034a1b4c36a889f1c250b560bc8ecc85a7040c19c42d18dda0b3602c833c858b02240fe42bf8256300215dc681040d0ae639a8ec8856f03d409e42b5a27a04f20e4c1c91a963532158c6d10db21df2157c4b7030d0ab61cf803282d71504083816a855712dc28142a99d0e388430b8e6e854f08dc6b742a58762024c34482ce834b19c40d242a38ce21764776405d84b6317a02cc05d00b20a04053890c852f0d0419f8d5a852715f41c241bb8376387a148c4fd1b150a3611b8d6c8517176431d85f8851315f48ef42878de23d1213cc39d073e275213bc40b0aae3c4c3a287470f3d00de37386e90aae128a001c003006d07be55d81ef158509c66f785c31d5503a659f8b490b162cca01dc46b00760f5c074883507f509ae3248a3884d316745a042658de21bcc5c3408588fe11842558ff1010909763418eae84971c8c32381d6847315542be84ee80cb433c8d7405f80ca017a11bc23709fa13d473442379cd613dc740405780ae123c7d242358ade2c72119c3ed1019084634482068417289451383b71475075e5a88b5d0c9628da0e5c5d503ae17320e3c0bf08b107164c6836b155906fe39987371615054e33e85ed052e1982097c1530ca204ba0dec1bd038a06fc0e58d8e837b082c0de81c71a81082e69c8d3684130df433041fd87520a647d641ef9592167455e41eba0962eea0f4c6fb052107261a18d288327064c6f485b9158906ee1a18d70835b016402291b6832716ec562418396ce15e42bb8a0082e72f545eb863b179d05c63b2857f0d9611e406f810482d715dc1fb8fcb010104ee27984f51acd041623c904308e503ee07d8b6f0cea2a3a07dc6730ce229f2072c6730ce22982062c88b0b8901e6263823680a70a5c2f6821680731c242c78eea800700e4001874900a61ca45a5405380f21d2401c805280f300e41198079164e1d4c7ad803904662d4c03c8b27018a19c407d40c5846600e40828b5d00f22c9c3a980c516b2176c08180e50c7e04ea072c0c500722d642ec82a11db203940b8821d02772ce451c4105807201e41198b27018a2d643a983b10e6a000c4f780e50dea0e640828b530c763b2c8e241058ea600e403c82331eb62c9a03cc74900f214bc388853f0072263a03cc0e50072000c1d883ad054201e41198ed902de27da03cc9ef0e921ca425c84cf1db227dc49389a3020a339c8b482b710c221ac16e88790f9a20442b08173027616342c881ef041601e208ec1ed0239039611980e4823b14fc78d410f8de219ac06c40e5875a00e455740c580720eb41198aaf000600e41d88233206203941d6875107320a8437a8ed916822d2c39b816f018a268c59384b9021e2d9443e887f1e22219409d84d91bca232c2fb8b52821f449c5b04105903e208443287cb10fe339c0b985bb16c9031601c823305423b640728b4102de000c5a583b120621c6c3a88b61020a043c34f8b5d0cd619b45a98b19018a1042087d1bb02ba0a1c22482b71e2e124a082c2a11db21cdc37a8399068a230c14388b70d1646ea07dc7ab163103963a483ad076200e44fb8fdb13ba275c1ae893480e72b643388ace8073177c00183b101ca01cc39183ad0ea60e6401c80fb06bd040625386bc81f71eac85485db081a0dac4f787370e461bbc12c8f6b130a0474043816f01ea19c432981e9118500e607d807306d6260403983b10e460eb41d482a10a7a00e489940fb80e6000c7cc40e58752425c03940c58bba08d2039c0c5075a000c03983a901ca2a6c5538aa50a8607b471e87cd112a1b8455840e5875a258a062c3ad0762275a039c00307620eb406280e501f601cc4eb40fb82be259c29e896480e701cc0ac83ad018a258a039c0e5075a031413c807281e300ac2f68d7a818b0ec477e80c501cb1d4c08185da818b0ec4057c101130101de3a487510d9501ce1d483b1075a277c54d810512ed01461e782eb1f41000e03b800300a233b40f983b1075a1d340394077875a15441af4073a26a047202dc56f1309000e2f68051000614bc3738cf704ea0f943a487530aa233b40f984c3005603d42938de30b52175421c8d5701ca0a141d6912a80a3000c297826500060ec41d683a90e920a842c48051130a2c742a080538e522d02028c051154226042a8836b164d01467be852f0e9207ac3a4839900a2014c4bb85410e523b62029c4b90ad61bcc0b7856110fa220478888650f9a208c2a880530e021504078801112c60ee4190810b03760adc19988b309b200ec1b4807280a7268c4c781651c7901464c885410aa22d82019c57902de12e48bd83228033277c00c89f8805f1c7c79e865280330edc4ee400387620eb41d487530e920a842a7800303e633b408e801920b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1276003866085e70bcc14f449b859a198224cc04d07a103260648f54804f0e7c20d401f804e007c08f426184e609b41308df2892f24ec4ba91bd12f912564e48bc303da2862249c5790ad6282a156ca11160a2b8c1568bb087a7078c8dc80c107a50b0e3b285e103960b0a1e6c57d0f521d94866843f03960f32244c489161e15bc4f34235846a27a2035c06b0591124638285370591107e20f85430a822c7a1e1c3c3144111b62368a9882631bbc09882c8891f234c46a889901a512362c49020891717e436d84d8890b15e424244898af615b44f6448793ea2ab2242c56b13d902be77e80ae85eb045c08982f485df1a3c177800e890740a461b821b14a91206530839d15d111fe174825088fb3a245a244778dea1dd20d2c53d0349089e3858226851719ac14542658dde09920bdc73702f5034e37880d281731cdc05c44718e662a2a056c569015901ae366806a816315a405840a38ae2028a04bc67d012d0f261e48ba086e309541b8446d87422962234ca63073a2baa233c935074a253a232c9dd074a2962231cacb073e2772230c9870ae22602184c30904fd0f8e1f1845b809a105a228d1951ba1113e115867314e1113621885d285f31bf42618ced03e6045417c444ba2522ca2222c5690aea282220fc41f130110c620683ff06b60b6c726442b94420e8450d442987362bca173d085155508fe11f827f0502085c17380710631109e8748aa8884b1cfc1cc90fe88472bd4556442193522e6220fc53d21a910765e6863d17a50fae261854b07d61c6c219875302860cda20dc4bd0b3a05ea20ac36515b9104655583a313e507961e5820103c910065c981ea85072fd414143fb96fe2d12031c0630b1e2e6a033c0670c7a479a1f9c63d178d0fb6591854113150f9e04d83e70c7a43da1f3c09b07ce2b6a1c1c6810f56160c202838312150f661ec89ca87d71c6c219854b0986050c2ed43e986ca27721f3c365131507a634481e887cb29b41d08aac862f1bec18b43df9766162c5cf410b8af2042a1edc6d909a90f661d28a1a87af02dc18c43d585da0a0a1e8d125023d0f0e1cd8a26827b0b6c273400d8dce1bac37c807501ea04f405e81df00190e162ee841507090e4e20581328137399c04d4369992644e4330434d816e062a16cc24d227241fa006c5e3049a00320ebc36d139505c62c58bc0813705c40eb83690135075e0b8834d0136332431e81a793160dac555409b82e2026c1c981d70afa1d94144855503963e3417f86771d5d05c60eb809b0eca0f0c0b8858105b244120b8c3c303ae026c1c9824b07a205c43918b55164227c4534911913122c4c5978733074a19d40344171834e1a040b8852f08922d5459089f113122cbc59d81070b3a08321e8c3c303ae026c1c9824b0a9e069c3778b55164227c4534898916261ccc2a08579020e0e9433a841b09722cea1e4c3c916f214ec4cf43c383ae026c3b2834d0786160431e898b06d60b6455543c98a8214cc4d543c38c7a075c04d839304960d345ad8b2313e629ac3998673074a0f0c598853300d2262a1e1c34d0c7a075c04d8393049629ac1d286730af2153c0d3898b162a150408383f701cd0f06534839d15e10e5e3408583121610148e58383a3364132085c3a30216061a08ec5430a6e26aa04dc383168a0e0c04d8b5482330c3c163409b823a0e5c1c1898901362cbc08c83699ed6332455441198b2a150c4f88f2511160da459d409b813616142ed81192209026e3d58b130a96130c4c48543040227c41b581ed155238b4534807f013504761c18b45023a0e0c5aa8b211ed62aa41d38e58823b0e0c5a2838313120dac55480cb15e22c844c489f1023a2cea1cbc383069a2d3a171c3ff05c50e0e1c1834d0c7a262c1b583bf15550e0e31e834d168e18f41a6839707062d6a1dec67323a50ed6338916c87071ccc31e834d0dde262c2a18383166216541b58aab1c5a332453589f301da19cc09a43839316150c2a587ab09862c541b58aab1c5a3324535820113e601fc0f6809b999a0e0c04d43978c7a0d340338b5b0e6618f41a686ef13162bcc5918571072e27cc1b58aab1c5a1fcc53581030ce60e7420d84b916790e5e31e834d023a2cf21c9c34d07262d3c3228a3281db03b41cf83a514b50e4e31e864b14690e368a6835283d707ac5d441efa2620dac0f7438b8cee1a7c36043898dd639321c1c40d0706111a1c2c6fb05b6200a1c1c04509d50e068a988f286f70f141e380c2869b075c34f81d709420cd41a6435b82360d6a1a6c34d20910dd60ea8356867b3fac27441a78eca1a040d3814b06790d360eb825d8e3a09146ac424b861e09720ebc1d7069a191c31e8b5683af0d34323872303ae0d3c1254373868e1bac21986e321fa3ed417c424b869a18f43238b5704960dcc122871d069a191c55686fd056b0d541ac81df0bca0ad20c2c0f703090dce7bc834c86df10640938504864f1cdc193424b84960d321b4c59d0e0a3aec4368dd70c1e089a0adc67502b50d6e08a802a80d312dc03443518b3a12f41aa83590766049c439434f8bca0d1a1a6c34d077e44121a6cb510c9a28cc1a682450e3a0d541ac81df1eb209fa1a6cb510c822d3a1a5d13f15c90d1e1228b6881a30344822434589920be21a1c0f7023d09d62a48274867b1d942bf85d4864f0e7467d43238b1e) (ReplayFast.packedGroup 6 0x8ac22784ef01a5061619a83ad00620ffc2f28179867208fc1ad41578032112c1db8069001100c601883350e923b542ab872b0dce0ebc1d68f190ea20e9c05b807101dd05560aa8159029a33e20aacd0502923502077c41b0672007417640b787aa198474d828080630ce40aa8031066a1d442d783a7075a0ebc3a98749073202dc7e98071040e03bc0ab80dc82e74464216415784ca09e47e98103079614bc2a7842d086a0f040c1898f020614641ef81ea81df155406ec1cb01b902de19a8155075e03bc19a815500620eb41d783a70ea61d442aa811b022a1ea425886eb098a02dc0ab823b095e11620aac33500620ce42f28751075a0ebc1d386fd047e033c0aa806f00e2047c17b841b01f2117413f41558bca0a0474d86610c56110a067c11b0899030e0b281551a8100c619c80c3066a1d442d783a707960eb41d78399020605e401880cf02e606147e9806f0686080402f81bd8996333c1f44173866a0e641d383af075a1d442d780c3020600c4067826502f20f2c3a981851fa6390c10084eb037a3b842c4847b04f227ec45788f303b205cc22841bd866a0ebc0c28031003a01c41d383ad0ea2030c176841a830b00c419a80c3075e03be00e847e819f112c727842d0a7a31645a6403182f20cd40618751074e0eb41d787532152046c273820123221bac26282db030a00c403882f7083609fc23a843e80630f2c0de85ab04a600c405b8009095a44c48588dcf1ade369463f80cf046e03ba0bcc33501861d442d783a7075a0ebc3a9839907d605e42ad44b1859a0822216c0190896113c24983f300d6393a0bcc01d02f2047c037847e82f30f2c20a84eb003a099429780f501f211fc7e98071087611ec176827913f622bc479817908361b9c296858903b22d8220dc2f70cc23a6c13f417993f60f2c2758178882b141400443eb8dfa152c08d811509be1c8416840c381860ce218cc0c10509030e19a87510b5e0eb41d783a70ea61bf42f2823f018604f42238e43040201bc068805f08290bde8a88318827b046c09e40c3866a0eb42f2823f0dfa030c274806f01a2156a061c335075a179411f8751075e0e9c1f5811b05b60d6c21684f9088601c4061841a84130f248a882f7041209f2257c6611d36030413e423b8cae0bdc003c65b000e08ec10b410d816e129206dc0bd01b60432256c3cb097d084e1e58201232212c2060d05708f502de06080b7093a0c64109827c890312046f842ed85da44dc13f43c1a2322c341e042f7816a0bb425782f704f9128e22a8c40882b0f2c20a8009095a263a20ac3cb094610542938d6c882b393c1158647082912b62648e82890305346c644698c22183c70c441d883a38fc2348ceb12a111a66708e7f08d639921e0c2791efa05e61f3870713620b2446983c108d205e424040a5814a12b2258cd6d0962149e0a68dcc816b02d405b86aa87af17ac0e642ed85da0c621eac3d705ee0f521ebc6ab07ae0a0a1dbcb3715a60edc576403f91863aec01f8b608a471ccc86245218e6a2d0a28fc66b0ce22c5a249c0190af2112a242c493170215bc5034235890a08d223fc28508fe0a0221ac7330e6e2fcc4f28afb00fe297a179c67b086a0bcc32f451d8b7a3742264c4ef0991146e29789f7164e01a459a4519974a2e3c0348a1683d72e9c5c88069143105ce0f581728a2b036c76882848a1f19ec10343258ce60c92286ceb513211426284895e89f7080427d4177974628545498b7302ee2e32285c2ff095103a62d580e88a13254c4ac87ad12a90e961d289f6855b005413281e50b120ab43398eb48a0f07b45a545059c9e112c2a080ed003229c41158e4f07e6112c339857909ff041c03544fb8de211f460342bf84021ccc39b9195166e0afc56644f9a32206142d581e489ef017c25844e989d2156a277c647221913ae1008733232a30221efc8af106623cc4328ee307bd13a6219844280d70ac40354497817a02cc257444d85b611321f9c22b07e6393a24ac2cd0d3e44b220dd191030a16ac0f286fd06b617ac20d912c82cf125c4e4415182ce35b40a88c7c82cf05540b38c42821b16d42e840c78796080409f810d018e125473e8b4a89b335ac0a68dca81d3107407484d8892b2dac1008a7115be125226ccd6f029a373a0b0c4d902c2053462144d99a82054462a44d58de23e9a265cccf126913264e090f512e513064c2858f130d073633b81cd0cbd12fe00484b0896702f4059831887d30fa44fb44b18b5644c474044af8632471a20ecd71029a3742156c2ad170d07ae20e86410c8e2f22074c1eb01d1106e18e863287930a7c24e40eb87920f7a073cf7d01ce2dec5c88a071702106c57f403381d624ec0ae89b512ea2684019897c829f1c240a744ad88aa10d2255c9c5171614fc5df4495943212545ba83a500690f7e5da8ce7171509e613c866f0cda19ac53c427984f22a3433a8b6c84f319c43398a7a83d707ac13c863b17260f7a13cc063176e162c5d141eb84f218ec0f5427980c62f02112c66f0ce62f2a055cb97015608942c58ba6825f36246f68e91158a3ab427e814d134d03ae13c80eb13c503be077812e868b17941a244a98cee1b2a1a2cf1f068a00aa252cd9902ad00362ee800c894737b40a68d8888af461422c4243950e2a5a0aec9ad136a16744e440c3863a090c0ae84570185)) (q (ReplayFast.packedGroup 6 0x32c1df833900320074019806300ce128435086eb048200740198677005a194c09c850a805b014482a802d0cc5019e33b81b1039a1984350914280c7032c1ac900f02e500c60008339027a045408d82cd01960cd43a9874907320efc00c8677013630d404c8029047a46d43748f7d02861a2c03384e707e200c4031842101e61bbc072848919b1050e32f8459018f02fc1e78f768133000419c813d022a046c16683350e92006461a87530732032c1df867701360b6c01581cd053e0f8424d84e700cf1a2c297814300c73df424481af0592026471b80630802063c03340998132031a09ec33501960ce400c801d003e116c09e804505021d24250845f01d104f60008339077e032c19a80190dfa047c07a801f003a1d2433b813d06b20d4c3738051038e073209ec01f08b600743a484a103ea03a622180d5095100ce74d8f0d229e03a41a94019800200cc0b3801880f7130c03d80c1822a046c0ab407ba3060cda00cc001066a1d4c3a880330672045408d83bf018214bc16680a5003208f48da82170dd2139c25280bf1eda3dda00cc019027900ce00086fd00f600ca0b9c35506720efc7ac817281b7307c8c087d080670efc00080c1223a14bc19c8335019600741cc87490ea63df420f80f9023e17342c48033046a09e437788af07da23cc0bb8f4301b505de4c88541165103fe28b85cc81f3006c07c813701fe194c017905482e70d64074ce4304f9030600080e90182059e38e82450bca46d2060c3bf0181055e1668d7a8287155408ec29322120372060c00101d20ce408a811b1992026c1668d7b014a09e408e40a5866a1d4c3a88339199202941ad823d080a030413f411d835e122439388d301da1bbc45781c3160103be37691b5047a0b6a074c0cb00021bf4074807b8e3a09147f98355066a077c2f283a70696433c79683cf1eda0c7403d40e981a20efc00080ed046a026c37780ef11a635f439386d110662194074410d8bb21872077c863115e1cdc16980ee81e704745a340ef8e6a1b6426b8afc81d32cf4591898b044627ca06dc98d0a822c92068c0d10cde19cc5a840d194da19ac53440cd97f22d32063cb710cea2a42061c7650aaa15f406e40b7874a29ba042c98f0a0e27da033c401150a19c453b40418d1e0fc4145403fa2921e4c0ef839080772d6458c83f71e8900ce02680490a1d00661ff835a800f089454a866b151d000619c8e67066a0ebc000804d075a1d2400387511ff2025400c80b7074e0f2c3a983990066007c00e8343023e105c074847f01ea03e4752843901a60414250914f0402105407981bd00be25740a186ff0076019c06182ad139100ee6758e3e80670cd41d78001009a0eb43a480070ea23fe404a801907e2040c05b83a707961d4c1cc811509ca10140188201006613ec250868b007600fc1f380fb16d6059c1f480c30a0e373201fc3e701f6031a01dcdd119c23a0c73f81650b86264c49b4033889e0342000c335020602dc00383a707960eb41d787530ea20e6437e908b01b6007401d85b711823abc787847f0586415c6da914f00de153c15d83430e420f4432b800102e600fc1f380fb00660f9c7be851a807f39947048e7f19c238fc02080cd19d6021201dc335075e036c00e8007020602dc1d383ad08fe01bc721834308fe3f4c3a487511ff2080484583cb0ea60e6401f90c70f661e8c297843b0dfe12847fa90fb0d16020c128829f13f607942c480ef09f6107401d8509064a143201dc4fb09d627ec10084d9007637d40728cd5232a05da01dc20108fa37146638dbb1b8e185c01d40ef8012113c15f8156807f3f4c1e5841509d6099410087530e921d441cc84a11fea43ec345829f13f610741f380fb007d036e19a811b000e045405b87530dfa128484190a90e421a84147843f09be125205bc3350e920e2c00340319d5e1554161400781b602dc19a87490ea60ebc018800701a60eb419c801d01d214542ea40db8062103420280b7066a1d243a983af000e034c1d683a70ea20ce408a82cd021a12c2069c071087a037205bc335000e02dc01883391cce17943a883ad075e0e9c3a987490dfa013400f801d023e0d1420b80f905e6114c06d829f0cc2117413f84b3060102de0188335075a0ffc21885e902f1001e0188335075a0e9c3a48751000e3c643958ed50dce10f405b40198e923b542ab8f19075e0074074400786720cd41d383af075a00640038e67082a00c41e5801d01a603a427b803100320cd400383af003a03a41d3804d023e03e407a83ad0ea2061403884391bc603ba0c2c49704121b9c2d840e9887a11fa069c335075e001c1d38e670062013408f80f5075a006420a820107961d440b08071087a10e40778de301d1001e19c833507320e9c1d783ad00620fc400c8405081609e4068840d04021d4437e811509ca13840698007059a1bb43908b1107960fc4202840b04f2034427d840d030a10e429285290b121bfc2864185896217b405b4007822a0cd4018840d07fe0e9c1e583ad0ea20584038835b059a0bdc20d827f000e0df433240d39ea20b3405f84a481a30fcc7278009162208ac24783651362150c56b4019866a00c40c283f100320ce42f283a7075e1bf4026801d01a2156c02f821280330eb41d783a70732006422584931c9e0024628810709b6219c4328e67113a) (q (ReplayFast.packedGroup 6 0x6d2047c587011e34ba091c1fb06160a5420740f9963a15a458f40f788aa0ff42f583ee81cf0b5c07340d39ad223643bd88a711a6226438085d90fbe377c8508f4f0d1a187430d81f71f3e0812064c0f70245006e00d81da800f001c68a40358e66232c43f874110461f3445788f302de03e401a83870ace066c0e783b90191030e12d87d0814b39b430c8e1e813b3f54345868d22de104200dc29d071d000e733800300360004040ca3306da262200dce67220a000e0018399066a000c684801b1fa9000e00180810002435a040c0032221001e19484d48007001c588800280db2a9c2488aa28007001c33881530136000c000833501ba1d4c39981c30ce21bbc419889b0a5e026c20f80811d620db403689868103130c6bd84e70bae064203fc5371305000e39180032265009e01382c8805b3e6455340038ce2054c04d81c30e66001c016836b130e000c036c4911305000e003867102a6026c0e1802d06d6261c39186ef0e6620cc44d88af0e0244ac26085230d1601b40d387df025a08840e2894f061e000a016c9630a862a9a013c7351ed1001e003872301ba44ca003c0810002001c2bd801f83ae24d2003c153013619c40408335000e1ccc37788331136007c3a087cd038614bc1d683bf00020274016836d1a2e086c4c18977126a0fc40ad802721a60f3459f402d939624fc03f812e803f09d40698d7a800f27f4399867102a6026c0e1808106720cd43a987490002399c00f845b005a14bc39191190866001a016c1530136399c37783ed0bb200b486c80a481031224391912b0102054c0b387330dde19c445788a30136070c297857d0e02069c2ec8cd907e209d427380c30dd21bac0e291b50d1a3f3a040c7232256054c4fe80438e6619c437788331136026c0e1911d1efe00b40408043034d055e2f2880282a70d8c391800106bd04b647988bb025a42820a1c5d9113622947b287de825f05940af819c823f088465e40e787ee039a08ec2210bfe13541f886dd204a08e2082c5410385010e2eb834680070a14021800282031ce41584037806e09da034c53500d103e61cf817a81bf1c2c0cc409f8b12064a04bc0df0579019633e81010ae6027c25382fb0d160b3c0a9807d011a06ac23782db08920fc432f84ed02260b3200dc299012e006c032859a81e719f414c834915020c7424e40ef8096357421781fa81cf1bbc07388d30e4e1b4486140e790c6039a075c1c3226503a637582f509d901d6375807481cf0f6c45740dd800228ec1b6899081ab14e484e40c78e920e2a031c063147102e6382817e814b28ac519893f145205ac4e5409d929e14ec5324095828e0a2203dc7510d8d019e1b190f080c7018c5ae406595020602031c2fd14dd01361358b5c805b0fdc1514007888245e406e400180020ce401680070e3609147f9813700c6046c18b402d800e1bf4000871d0033091415a400b856e0e22003c00700620002003c3bf01960004005802d000e38b40328018801700b40038e67066a1d4c3a483391c5a0064005804d0402156c02f85ab015602146f5404d96a6121413281030d0203b475280f320ae0b0c224847b0a5e0fc4026867301cd01361218a89041a2a0a016ce2d00ce001e0008e2d003219ec00383390e3e030406381050dd6090419a8753005a01340228318805b007438f867b023e03e407a83571e5a0f3c0f180950cc610dc23d40079c5a002c19c807b005a0994003810301da06fc2428b5d1066230c5b088651d7603ac7a1812f02b901ee00c80011c5a045408d82cd0149019e1c18018806b15bc05c402d9c2a006606583bf00020064016855321c900b60008e2d00321c7c03d8339018e3a6c00e86fd013a0f8c0058335006a019c25086eb0e921d44120871f01d201dc01680d506ae1444223409d867201ec00080190e3e0cd40318751208e16bc120809d026e03e4329843720aa3c02063c063000101ee00c854b00f60002019c57d02390066000801900633f6c3a48334803303bc00083350e921d4400c8e2d1cce0ce400e801f0066116c06386e700c6128401880e881df002c7168e67003200d60768f7d030600d2063c457039900660008e2d1cce002c37e8339020646c408a811b059a03bc38c80fb018e030c00c40c78672046c08a82cd022a000471683350ea2041406383c922a209fa063c029042e0a6c0a180c70d5504f6378903a820b08f412083c88187041403880c2806b099401a8b5c825f2cd466e8b26820b030c2aa834c803308045b580b7003100ee31d8b5880330064537403596a600ec593401993ee2c640428034801738b473380190016097400040f38d023a94188810481a7175c1ee4099871a0e42041c0830cc100c622f919b07ad002e00c80010062002c3d5806581960cd419c86fd0942007438f875301e6195c0328499009243ea005c031066a1d240658019072e00c400083350ea61d2406583bf0672006433b809b0e460074019809900c61b9c17988bf2336114c3518ea51ff20a0482b8e4321f60d4c21e80d30016415402f812e81331d2404c84a10cae03ce3a987490cee11e482b8ea481330074019809b05e622fc8cd84530d160264752827b03150266114801d035e040c29780e907e208d439388d9114e234c43184db16420434591403180020ce401880c1000200c438f83350e92) (ReplayFast.packedGroup 6 0xd44c2402784ea0fc402d8eee804b008c4a786730002007c06e87010e46009488c8040804b119c013852f0049009e4a786730e021ccc04d805b0591009619a87490065008600180dd0e660004011809b0042006c00f802511a635a4013841f129e261c49f8467098619cc2ba821b09aa175c0d8402786da150c51840258de200941b68a1b077a28c2012c6f1129e0ef44c340218006037439980010046026c378807f1ad2234c46d88910036007c010867323a6436a010ca6514ce03544a7401b8196000e391802301361bc4016801b1faa0964010802500563dfc80a86730006014c297854112c644cc05782210e66135477788cb1ed21b6c1f887cb0afe19ec239850f089201f415c848d0339009639182590af615e404387ab1efd0086391801b04b2008c7ea802d013640543398021004a3dfc88c806b12c62a8c083810100d1009601190150ce63f5404d86f1004a3da439a88331e22226c08e8090804b008c80a86731faa026c0378aa30e0a009a010c723003609642b78f688037008c04d87230de2405433980251efe01b400d854112c644cc1d082210e6620cc26a8eef1e221b742698332803701b40128f7f0042008c80a867301361c8c0298399031a44cc3808d6905aa234c04386930cf603dc1f88c41011e022c00d845306f5009603280218046405404d872300da00847bf911900de258c551915f096e234c4318cdd029202e48909132804301b401190150ce600b4391912b01361bc4010852f00f20fc4206812f004a1c7489981a70e6633641d0809192c614ec55140218046405404d872300de258c551915f11a60c9c54d83ab226600847b4406d80da3dfc2b58f6880db00b4391912b00f21014043856d1ed1014e39180ea805b008c04d8723005a014c0368fd504b215d480a867300563dfc20f806b09fe258a036c02d0046026c19d80911efe107c2b890150ce600b4391913300da3da2048c06500a501be33983a1023d01b63808d690386163c46d839d074238dc4778f091e0e224448a891323260b9406b8163022101962c28e790bb60ffc206811301e1014e016802301361c8c0ae80531faa080412c8575202a19cc65e822112c601b40f68c0e80a70574016802301361c8c8998fc90e661c0480a867300ca3dfc051818d0742014a032c0230e4644cc04d815d1f92234c80a873300ca33ec0f785ab11de01bc1d9812d031901be0ae809b005a1c0478381631c6e23bc17283b31e12226439987232256094c01186f10676039404388af094e0e640c681c506ee3d4c04c83bb034e057c4148ddf04f63f0c1fc87951931019601685691ed1014e2128aa4809f406c07c40418002008c04d872711a6013c11a8040809f28ac1ec89cb14761ccc524404180821bc410d83bf14b603644e840438bde120a020ccbd077e03b2011ce2d0e4644ac01180410086153c1b94043834e010401184f10e4644ac04d824b038a19ac0278f7f008644cc069854100a6048c12c40538e6619ac08b4043834e013c02087232256092c0218022809f0104391912b0496071433580230a9e026c13a84c30f5644cc1f88ddf112e3aec0ad80031e861624077404180461c8c895834f005a026c0d380411efe14f46be88d9114e014c02781c480a71c0c011871f0e4644ac04d830f22661b1434588c923020432027c7230136008c278866b01a644ca020c0230e4644ac2a587ab00820194027830f025e08f413f4041804600ae3d5800280471c8c89580410e3a0094122802b0136092c0e280231efe447402983b10b0201bc043809101260bbc7f9914d01ea06da037c66b0aee039a029c023223a3dfc01587232256092c0e2866b0082091404d82590af23fcc8a680eb0b363422020c1a7035e00ac391912b0136092c0e2866b00463dfc88e804105aa35f412c808711a615e42bf810f0d2601ac1f88a9b042242dc16082c708a6025a011c02b0e4644ac011802b0aaa1c8c029912a8047008c001402b813600b40ae806f0e3a1c8c89582451ab20714335802b0ab63dfc61281a5010e04843b3816c824300b47bf857102ba1c8c2ad8c270402096409081671bda34cc0cb849080571c8c895806f0056000c0e2866b005a09642ba815d013644cc0e1839902a500ae31a871d004a09141d88585009e00ac7f981130365059e10089eb1bd901be0d3809b02ba35f44688ebb035e1c8c895806f061e1b14899868b03de1d620afc1a7013605746be88d9114e17640d78723225609fc11490090c3901be01681a7013635f44688ebb0e460714335806f2265057685c802c82b7090418441538e461d9c0f4409181221024108407f9d620db403f89868263052415540438e3e000404d87231efe07140d380870aee0fdc2ec91331d86010c2a08963065a036a020c723035e3dfc0e281a7223a0b54393808711a62264020411792c61c0c2ec857907460a1c26a8329026101ae05783a300d501be86580d280cb0ec4000809b0e46147c0e281a7010e1c0c01680530a5e1c9c46988d910a21dec0324053809e04bc11e8052809f0234037840d022e013a012c025047a2b92097c2e305e101e62e982390dd21bac26384c5022e0c0c8da40238aaa0004202872d004601e4108412d875619ec209801b0cf6100c251412380021a3c0078453019207e409140c981260ec42c381b90192)))) (q (q (ReplayFast.packedGroup 6 0x41b400d8af70582166c1e2803901e60c34162401b87362aba005c8c10036001c39e80010cfa0084160859b05320ecc1e2800b093a00e42438f3b0822027431d8ee311ee34ac163403982fa0b3404680a0804300841d98001000e108c00d80390016000400380bb187e108c01d863b0d1a056c1e78f8b017e077c74684808073000400380bb065a307c214800b869e002a010c001000e006c150842300722a9c7a98001000e108c00d82a1007200ec05d8253214a432401080470fa2015448a802c808f000421180bb00761a34384863b0bb21cf400186f102b6011c743814f0d56127c6cd851d1d09011e39d837115362a8c1bc81fe807700045554039800e0cb41cd891d123e2bbc1298af9005a3d4c214402d8e7a18ec3ef868d183e1f4444b889905c23aec45d8f430d721aec2cc917c80371bdc003800107ca00b419680390766006c00090a70e3218ec77187090d1a23d445290e5219204342978aa3154a08a41a840398002063438c839907220d5c864914c805b000438c86f7214e036c00dc2e7048a1e5c0058ff30bca144a00cc01902b2065200cccff029a3432009c19f059500462d580ab1d59001e00390c9000e230400884cf000e1e9c00086f10016439429780130032176400d866b005a1ccc3848039154e2cb4027802680731a34384866b0de215c402d85230b1e2caa016c52f003619ac5a68571166e2ac4290886880372d7c3848b490ae22ccc55684b70b2a1f74430886310da22348b340198de22d6c5a387330ae22d5c335883310ca2cc47458aaa8027262c4c68013130e1a34384866b0de215c44d28522802719ac2ec86f112da26fc4d785710e1e009c39a89b68023001c46080070f4e002c872855716462ca40278b251636016c58f400b8e321bdc00c40078022000c0058b270026001c38f86770a9e3c3c75786a105fe16a409c83750095001e0009133000600045ae866b0e660d3c5ac803b0e122d0425c856b000e2aba009c0012266000c00d8b3500162c9c00886f10cee2d041258f0f14de1a2c33980128037000c000801b16b22d743358b3500162c9c37891330d1a2d04009c70b0025006e001800116ba44cc0018b350e161794122871d0cd6002c59386f10c621a2c5a080138b3a15ac291400b8022011c008800b04ea0fc4000913300062d740098b5900761c24346828b112e3aec4508ee3021a0ecc0d04013869e002e00880470022006c0058003166a000c0008b5922661c2c008801304d200e2005c71d048a3d4c7f991b5078e002a00dc0110006006c016800122662cd45ac870f1682167401c80478cee1d94144814b219900e689986f116ba19ac3468522805b000c0008b3522661c2c122871d00362bdc39b86f104ba17945ae8b410cd620cc2ce84bd1f2e21c429183b30d160d4c1b7863880370044009c00100062d042b7856d04b2021c20280788023000c029802d002200048998b2700262d645a58047003619cc537859b058205a41d98b4100723f840d4401b800244cc3998b270bb21bc44618ebb10f2006c1f883f7010e2d0401c81a91e560ecc0b48449041e0e4200dc001027a046400d405b8de219ac00f40118006014c016800116b244cc3848af7164e004c5a5804700b62d042c780110ce629bc18786c50d161d64479887b03523cac0b78449001e0962008c4b90b1e1c2439b86f1064600441bf8d1480b7000c0008053005a004c5938af716b244cc38487370bb22d2c37880870ce20fdc4618b410972406423b896a808f2d6489987090de22d74335868d224e148a016c00100ca00048998047005a000c0298b591696016c59a8069010e242c202919b088601c4485845306f60b04096838280d3165438487330002000c3788671118622bc75a8879111a0ecc03482590f3645aa034c0d5131d011e000804700cb1eac0438671005a000c0298b5922661c2402d8b4b0de219dc5a0858f0646148c1d9868b1e5e152c26190a9067a0ffc329813701e1011e0018001166a014c5ac802d00b62d2c89991150b2a011c338808712161014224919b168210fc25e8eb30a5e02b443e88710a0605344c74047800244cc0018b4b166a16540df85d90de220cc45785231d6a21c434583b3155e19dc4c78af70a720c840238fe70e8e1b140f8830f14dd00b6001800100a62d645a586f116ba19ac01d806520f61eac04384a7005a44ca032c0030002014c5ae866b16961bc483d9133166a007c5ac405b800641ea01dc03b16b9014e1a7825d048a1c7400080030de22d743358f531fe62b9489983b301fa1ccc029801311863aec02d8065157e2b1a032cb2710d22cd202dc9bd0eba26b2029c6fb02ad01063788eef10660cc444d8865091500d6399915880670e0410c402d8e661a3442940078bb2001a00fc70f0d1a007a013c4b706560aba012c4b70e1e0772011cfaf051500867c38aa0803f1654291401b94de088455740038046026c001800101ba006c00f802506da286c1ec8673004228ac2bc81048043000c01086fd004e1c7c015c4c303e633b408a82d0804f008c0018001004a0db450d867300360f6400f80dd0e021ccc04d8a2d0a760b242b78a2e804b000c000801b003e00842db80dd0e021ccc011809b0de2253c48088ff127e119c339821b004a009c19a8981074e15e44bb81c31dde135426984d10dba) (ReplayFast.packedGroup 6 0x1c6402a8339007204545728335042a1d2418d86ec8017002c00b8050802300ac16f400b802e44ac8648011009a1a1c00b912b0096017c38c802f0bba358c39783f10a5e014c0058015086e15c4031402f802e012c89587a7049e1c6402f804d005e0044021872f00a614bc2ca90cb11f222447478d3100b900be00b802f0f4e44aa017c011009a4594008804d0d0e005c895804b008e1c642ba802f1ac60fc439780530a5e0e1400a90c9086e017c031cf410d1600ca017c0170096011c2ba824f22561c64008804d0d0e1be402190c9006e017c00a84b70a62014c2ca868d221600cc09383f100ea181a015c137005600bc126404d802e000c11840178022177c0268e6700062d4c864801680571c7c82040178022177c02680170bbe004200bc0170f4e00aa00bc0110bbe005c4608003045d005e00885df000608bc0368011000642948728b4516a20fec2978069002e079c2538b1301921a3a00bc0030e462d14597806b16a22d542ca80df002e0ecc031406d8022177c0019105168a2cbc23e844500d201ae297853921ca2702034c003165e2d543858b450b2a2d443e085c70766222c75d90cb00c73d4c5a740118022000c733910480bf28b4551836713050176514805d153d0146883912a8087010c51a40119cce004400188c116a500467338011009b000c88240118022399c0154049881603a42e740318972406415c83f1034500ae0018b528037165400bc5c50f763d0a008c0030022399c1184015806228aa008ce670f4e000c21380d1002243240018b55165e3d4c20090510e160ecc75a86f51551004686480030f4e2d445aa8b4501a2109c852800707f62cbc00f8b4e801b0034303400b8e321bdc26e86ec800f1bcc37a8ab6800701ac065806b1c5a001c0358011001600ac17c8339003a000c00b833514de1bf487c83a70ea61d243a8871d0bca0d140d881ad0932012451c801504362c9c329820706262c641fb801a805701ac716806b00161c7437e85e50696092401583350ea20e9c74d866504661bf437684cd067100ae37e85e50dda0b6c08d8338801701ac065800a802b1bac37e851301fd002e035833500d6004400a871f005638b402f83bf00da000c003801714de086c0358339003a01340288355008a0c4c005402b8dfa00aa02fc003000e005c2f7806d14de018c18a821b00e1005603580cb002901363b29139049a0ba403d4015802e001c001801500d638b403583350006001c00b806900d61d441d38a39009a015400e86e706d2014402280a680a3000c003801714de086c0358fdf01ea0d4c79683131ec2002a026c003000e005c035801100d20e9c02887530e921d4408a80cf009a001c001801700d60e9c028809514de28e410d824718ce09cc7018fff1e2a0c4c8018125056e36e47048cd11b2e38bc6a9405194de17bc031831500e2086c51c404d809a017c05e805080d30ce4035405f809a3e2c82a8ef8809b3ddc1a981d303c23be2008c06b1c5a004200aca390c7e2d62008c04d00d60cd4063800700d6005c0268003066a0efc065807d0e3e00543a987490ea20e6419c8011003a0b6200ac3bf066a0d5418980768023001c00880170bde000c0df8d7b0f5642a42eb8b6b01f60fc451c826f0279004603580cb009a01ac1df806900d60ce4081801700060efc0df80b7000e004400a8a3914de19cc10d84d50db6176402f401180d60ce4060801700d6000c008801700061bc405b8a6f0ce601fc0df807880ff0efc035407d816e1bc40df8a6f0ce601e64c78b4b16c22cd404290310a723efa026c06b0196005c0038003009a01ac71680070006005c18a8063040202146e1405f8956061c5c540119992017c2ad801080e3190c701406f8de20ed2036c017000e000c51c406b802e001c89540698e3a3a5c74d8d5880af15c425b870b0b2a015a032c68f001e0fc42248e10802f1c643b1801680632a841b38980802f00c400b80070095005e38c80170e5d01761b3897e802f005c2b880070aae28ac550836708c1011e02389ca804f19ac0134017802e00c67168030802f42940188719000e17bc3d1804b04ae005c55080530de21cbc864852f154612dc385859512c6010402bc05702b2053469087da80af12dc2e387e1111e052468040418e663efc0ac82ae804f1924384868d028622f435d82670185005e032836713020d9c10e80070e321e8c1278649009617bc12b805300ba182c39790c90a5e260c25b85950bca009c1608017076611247248d4f1309009e2ca870b0e6624043788c3f12ee230c0208fbf004e148c75a859f077221b41fa81c101ae015c6444065800e012c38c87a30bde095c51580530e664324516893f021221a43d683c307660b02016c32d0059017610e836701b6262a029ca3b22462ac2021c98b06ce2aaa018c043214a1c643d1803100a50156065803b0671014e003804b062a093c02a80530c920bf470140558856286c51d893f144228ac33987330151014e7f48a54809728c45538367130d011e49a836713ad010e38c8007008600f68ee83348077007401cc03922823c0c572403986ae0d5401e82b68043163c521401b9bfe09cc630400b84c2017462e400780060004003800b0f4e3d34836801b15ee0c3c34181fd0582166c14c8089078e00e4041400b800e0004001800b1e9a)) (q (ReplayFast.packedGroup 6 0x644c8807f0e6619ac4b186f500a200f44c587970a5e00d403e407f8ae6013c036897e80fb43240264079a18e00aa03bc7db096e2184030c86d1d76165403040678e121c2c598405d9fae00aa017c005003201dc4ed400b800a0006001802b2192017403c80150002002c49f4021802a28ea005c0150002002c0338055000200840178d41028e1fcc100402180ce015400a815102c2366c63c8d6f0042018a03bc077225e26fa03bc59d00ed019e0018001077e019a03dced5005501e68c883388043000403c8021147d01e6000858b0b3a291a03bc58f134d01d63cb802a80c301843ae4073966216740b8403387e200ca02bc761005500ce2988032801b0ea40064043800a263201ec63b008500ce2b880328077015c01e803b182100f6307803c80af015c60884f51d2500ee01d84f50c223a42037c72b005501364c18015009a0012036c02b0aae439c6ba4067802a082a031c063000a2612031c001002a28ba030c3410e25015e27982908083004459880410551011e0ea910e808b0ea41838ef700b2080c00683c70721010623480a4803b00740028980803b0004515801580ae0cd402b83ad04a6000c02090b500ae017473b8045003a00641b08009129e00546fe8e3904da335c3d88c72808b015c00e8253008e0cd2020c01900820cfc12a8263003a094c52680a71c120bac723404180820184687404180320d84020896300c631ac00c836104a6000c0228fe322c60f2c0048e1e808b018c00c800300ba0112031cd0f00320d84020896304de007400c825300060efc52683cb01c60c540e483ad116a0cda00ec01d0055009e25b859508e1007600c8361003a26247eb898b0c7e015c4c88761000601540138ed50e561c5c4c18595077e018a00ec0190056007410f405f880e1a14373872e80af01040028962808f0eb418a404184a6017a00ec761003900e60028038803b1db43954005805600143d98557005a00641ae802b000a1e8c5588717154616dc02b876104be2a84027801d00821a2c0c44005805a00641ae802b155a019c864805715462ac4036868b0d1a2aac2f280050e2a18bc2248aa50832011a036c02d00320d740158ab121922a8c2ca812b00ae019c885801d096a35d4550406780320d74015806721922a8a033c01906ba2ac4016801906ba2ab454f84a70b6e2acc2ca8067097a2a92035d18b065a1ccc021805080d31d843418fc480cf14e46de4063800224fc1168063066a1d4436140639c6a0f4c094804480bf000c85e40578a5e00641ae802b213e00b429c8aa306c201360008a2c8093155c0154037894e00b602a8003215e009c02a8aa6804f01544c3800100320154875401980aa000c00c8ad6803f155c027401980be000c033803700d21ccc03186f1003201b452c85390e161654339804115a2007c66489dd08ca04d200fc00314b219cc29c86f1153211b41108cfb120e1d04437814d02b220447fe8502803301b401586f700d200dc033805f00aa000c27885390b2a007c35687b30ec21a0c7f380270732015c1ca8ad10b0a138c2d5820108c600fc00c402790f61654385853909e21bc439988af00de01cc0b6820113ba07b406a8ad50b561f0444784bd0162421c6f782e510e22134280401f80d20a84033801f00561e5c034805f0a721bc4033800315ba19ac020855715a1007e3788003004e012448b891915ba2b6c335802d003d012601380490002000c54c402780062b740138ada8093000c512403780ce017c001804d00d200dc02480cb15a22a6429f807115a616543858e8b00ee218c0a68c8080d3000c570403780d2013400180370de61bd45688cc9153101a60018ace806f00ac033805f000601a40a6816500ea01ac0018a99005616543858077006e2b4203bd0dd1d1501d6001805f00d2059402680671c5a332452c8ad10cea01c4569804180ae0102038d0c9005501a6034806d8056000c035d0c915a501a6015806700be000c29c85950e16171c446888f10c621c401b8ad102623372026c02b006e3854033805f00062b3c56889dd15c21bcc08381ed0e66177c4ee8465009a2962033c56900062b52031c00315b1017e001897080ab2304015403980060152015c039005501761df83ca80ab42f44b14053813e09c456240518de219ac461404d8cea280a023ceb3211a089a01cc00100710046008828c800f1bc40034045852e06ea021c68d0e1a3aec4508ee3067e043201ec4f309fa362201dce2709ea3552017c02f0073000c033402f83ce000c0b2815900723d840228155005e347201cc14d00061ec40f380b301c600e421e802f09b2353465d8d611aca0acc133846b0ab2455450d82a5145100e6001814d02ca05646b68f511a3900be2a98141027e02cc6f0402b80060d7a011c0231e85007629885950ae212dc10c910b11e623e44318891028a337200ac015129d005e6cd80b51de21aaa00ac2fd1319004609d82a6801b455c6d0400b944a04ac5164003801a002c0158002801b002c006800300020ce419a80cb0ea63d6c00e80110265000e006800b0002000c8648016801b002c00a800d0057177430140158006002c006871d000200f400b400d8016032c015800b002a0034000876d0075003619a87510002102c006402b8672002a00ac00b0002000c00a801781022d4a00ac0010dfa) (q (ReplayFast.packedGroup 5 0x15400880090016006400089630006019c003804f0a5e0c7c007800d1316176402b804f0e6601344c3801d096e009446283f71fce1a044bf400d80020032007c001001e004c006800112c618ec03540118092000a005c00b132100260008005001200040018049000e01540278071005a00e4037874500ba14bc4b189910e66013400e898d1312165425b866b021624d400883a1129e019403140118062018a004c055000601240278071005a01742978001006e001400e8991009a26244bf83f709763722001c075007a018400f800300d200440048001002a0134010804b085628dc253801b00da00ac027805b002d006e00a8a288007000c0308001001201d40108015002228dc3468023002e00f4025801b0ad2018a00dc0210c76005400d4023800201a4004804d00220e4c3438035007a0074373804b0066181a010c0151469006e5108015144a01ac51a4017802a28ca008c0210013015400884cf009e018400480750002005c25b8005008600b44c885310035005e038804c8023000400280350dd201ec3a3805500e2010403a8061003a139c1f8913100210026038804100c2000401a86ff0012005c002802d003200dc4b1804d1322262418f806d0dea1764013801c802f01d4007c001000a262a004c055008201d40308001001e0fc4031800900e60042004c0550b56000c0048041002e008c066822b0c76014a011c05500c616ac1d9807b0e92000c03a8001071e00fc1be802e802f0184009c0010085004600280431312262c0118990801f0004030807b0e8a1d1c03a843f233611cc01b400d800a2622004c01f00ea00f4034807b1b363b7c1008051060a018400b800d0e8a1d240048001031600440078036802301448cd843f0076366413d876e801b00f4028807b0e8a1d24004800d00ea36841c781d106fa4674140400d8796444c7c482dd008e0034009804480130144034803d00ea0184000830504022eb46cd8ed11dbe0a0c070817500b245ac13f8251005242c400280090022013201bc005006d010601a80610dce000400291e3003e00de021803712fd00ee1e58041178e0edc01d8dbe8057017c0154069a13e00aa030c7b300550146872802a807b1cc401540398e2a00aa01ac72f0055006e001803500362b6a01ac0610b2a031200fc02b0016000401c89630dea00f473380690f6601e44c48055005a253c297804d13220e84339801f006900f6015800b0002258c7338989008600644c8803d065a462c4c5879700a2155c00e40518056000400589631cce262400c8043132200f4196918b13161e5c297832f005a432403b804c807b00ac02a802d0002) (ReplayFast.packedGroup 0 0x399c0388001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34716 : (runProg 6 (evenMask 217) (s34716,get4 s34716 0) p34716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h82 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z5010,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1741 100),Z6175,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2607 u116 116),(R Z7516 u82 82),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z3741,Z268,Z268⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5270,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z6855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),Z7791,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z3999 u32 32) u76 76) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1204 u32 32),(R (R Z5565 u109 109) u127 127),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2210,Z7062,Z2210,Z2210⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R (R Z4828 u32 32) u76 76) u96 96),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1461,(R Z5766 u109 109),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z7279,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R Z5075 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1787 u36 36),Z6578,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z7604,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5342 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2032,(R Z6887 u82 82),Z2032,Z2032⟩,⟨(R u117 Z2854 117),Z7839,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4441 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5611 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z7152,Z2235,Z2235⟩,(R Z3069 u127 127)⟩,⟨⟨Z684,(R Z4866 u76 76),Z684,Z684⟩,⟨(R u62 Z1518 62),Z5809,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2417,Z7364,Z2417,Z2417⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z948,Z5159,Z948,Z948⟩,⟨(R (R u100 Z1866 100) u104 104),Z6752,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2671,Z7661,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),Z3830,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1116,(R Z5389 u127 127),Z1116,Z1116⟩,⟨(R u57 Z2102 57),Z6913,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R Z544 u76 76),(R Z4759 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1347 28),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2258,Z7193,Z2258,Z2258⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z4892 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u32 32),(R Z5846 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2469,Z7438,Z2469,Z2469⟩,Z3447⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨(R u28 Z978 28),(R (R Z5236 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1928,(R Z6798 u82 82),Z1928,Z1928⟩,⟨(R (R u117 Z2767 117) u125 125),Z7769,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7007 u116 116),Z2171,Z2171⟩,(R u57 Z2948 57)⟩,⟨⟨(R u28 Z563 28),(R Z4785 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1402 28),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2318,Z7239,Z2318,Z2318⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z749 71),Z4969,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7476,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5030 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),Z6315,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2612 u82 82) u116 116),(R (R Z7537 u82 82) u116 116),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩⟩,⟨⟨Z287,Z3757,Z287,Z287⟩,⟨Z1025,(R Z5290 u109 109),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z6863,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),(R Z7809 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z456,(R Z4030 u76 76),Z456,Z456⟩,⟨Z1209,(R Z5580 u127 127),Z1209,Z1209⟩,⟨Z2219,(R Z7077 u104 104),Z2219,Z2219⟩,(R u57 Z3029 57)⟩,⟨⟨Z652,(R (R (R Z4832 u32 32) u76 76) u96 96),Z652,Z652⟩,⟨Z1472,(R Z5778 u127 127),Z1472,Z1472⟩,⟨Z2401,(R Z7288 u116 116),Z2401,Z2401⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5116 u32 32) u96 96),Z917,Z917⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨Z2657,Z7615,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),Z3795,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1080,(R (R Z5346 u32 32) u96 96),Z1080,Z1080⟩,⟨(R Z2051 u36 36),Z6892,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u117 Z2864 117),(R Z7845 u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z500,Z4541,Z500,Z500⟩,⟨(R u28 Z1290 28),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2239,Z7160,Z2239,Z2239⟩,(R Z3118 u116 116)⟩,⟨⟨Z693,(R Z4870 u76 76),Z693,Z693⟩,⟨(R u126 Z1535 126),(R Z5817 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2434,Z7377,Z2434,Z2434⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z5178,Z958,Z958⟩,⟨Z1871,Z6760,Z1871,Z1871⟩,⟨Z2679,Z7675,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z336 7),Z3839,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u82 82),(R Z5402 u127 127),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u121 Z2123 121),Z6940,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u28 Z549 28),(R Z4766 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1359,(R (R Z5635 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2269,Z7199,Z2269,Z2269⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4903 u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u96 96),(R Z5856 u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2486,Z7455,Z2486,Z2486⟩,Z3454⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3713,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z982,(R (R Z5241 u32 32) u96 96),Z982,Z982⟩,⟨Z1936,Z6812,Z1936,Z1936⟩,⟨Z2772,Z7778,Z2772,Z2772⟩⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z7023,Z2185,Z2185⟩,(R u121 Z2956 121)⟩,⟨⟨Z599,(R Z4793 u76 76),Z599,Z599⟩,⟨(R u28 Z1409 28),(R Z5725 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2351 62),Z7259,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3317⟩,⟨⟨Z759,(R (R Z4981 u32 32) u96 96),Z759,Z759⟩,⟨(R u65 Z1700 65),Z6029,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z5045,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z6425,Z1755,Z1755⟩,⟨Z2620,Z7572,Z2620,Z2620⟩⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨(R Z1048 u53 53),(R Z5302 u127 127),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u7 Z1997 7),(R Z6872 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2833,(R Z7828 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z464,Z4179,Z464,Z464⟩,⟨Z1227,(R (R Z5601 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2224,Z7101,Z2224,Z2224⟩,(R u57 Z3033 57)⟩,⟨⟨Z656,(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127),Z656,Z656⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5788 u127 127),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2405,Z7301,Z2405,Z2405⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R (R Z5120 u32 32) u96 96),Z938,Z938⟩,⟨(R u100 Z1797 100),Z6725,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2661 u116 116),(R Z7621 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3822,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1086,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1086,Z1086⟩,⟨(R Z2055 u36 36),(R Z6896 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2885⟩,⟨⟨Z517,(R Z4734 u76 76),Z517,Z517⟩,⟨(R u28 Z1302 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z7167,Z2243,Z2243⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z700,(R (R Z4876 u76 76) u109 109),Z700,Z700⟩,⟨(R u126 Z1546 126),(R Z5826 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7386 u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5185,Z969,Z969⟩,⟨(R Z1897 u53 53),(R Z6779 u82 82),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2690 u36 36),Z7706,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5433 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2138,(R (R Z6957 u82 82) u116 116),Z2138,Z2138⟩,(R u57 Z2938 57)⟩,⟨⟨(R u28 Z554 28),(R Z4773 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1387,(R (R Z5640 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2274,(R (R Z7210 u82 82) u104 104),Z2274,Z2274⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z733 71),(R (R Z4924 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5866,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2504 u104 104),(R Z7459 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3470⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3719,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z986,(R (R (R Z5246 u32 32) u96 96) u127 127),Z986,Z986⟩,⟨Z1955,(R Z6824 u104 104),Z1955,Z1955⟩,⟨(R u62 Z2789 62),(R Z7782 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z401 1),Z3881,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1169 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z7027 u104 104),Z2189,Z2189⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z611,(R (R (R Z4800 u32 32) u76 76) u96 96),Z611,Z611⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5742 u127 127),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u62 Z2360 62),(R Z7263 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3322⟩,⟨⟨(R Z779 u32 32),(R (R Z4985 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1712,Z6043,Z1712,Z1712⟩,⟨Z2564,(R Z7488 u116 116),Z2564,Z2564⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R Z5056 u127 127),Z869,Z869⟩,⟨Z1765,Z6471,Z1765,Z1765⟩,⟨Z2632,Z7598,Z2632,Z2632⟩⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u117 Z1058 117),(R (R Z5314 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),(R Z6881 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u53 53),(R Z7833 u104 104),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z485,(R (R Z4319 u32 32) u96 96),Z485,Z485⟩,⟨(R Z1232 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,Z7124,Z2230,Z2230⟩,(R u121 Z3048 121)⟩,⟨⟨Z675,(R (R Z4860 u76 76) u109 109),Z675,Z675⟩,⟨Z1500,Z5796,Z1500,Z1500⟩,⟨Z2411,Z7326,Z2411,Z2411⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5125 u32 32) u96 96),Z943,Z943⟩,⟨(R u100 Z1848 100),Z6742,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z7634,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3826,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1101,Z5380,Z1101,Z1101⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2899 u64 64)⟩,⟨⟨Z538,(R Z4745 u76 76),Z538,Z538⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨Z2249,Z7179,Z2249,Z2249⟩,(R u62 Z3182 62)⟩,⟨⟨Z704,(R Z4883 u76 76),Z704,Z704⟩,⟨Z1568,(R (R Z5837 u109 109) u127 127),Z1568,Z1568⟩,⟨Z2459,(R (R Z7409 u82 82) u116 116),Z2459,Z2459⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R (R Z5209 u32 32) u96 96),Z974,Z974⟩,⟨(R (R Z1919 u69 69) u109 109),Z6787,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u117 Z2758 117),Z7720,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z344 7),Z3862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z6986,Z2161,Z2161⟩,(R u57 Z2943 57)⟩,⟨⟨(R u28 Z558 28),(R Z4777 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R Z5645 u32 32) u96 96),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u100 Z2285 100),Z7224,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5958,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7465,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z990 28),Z5262,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1974 u104 104),Z6838,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7786,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,Z7044,Z2200,Z2200⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z623,(R Z4816 u76 76),Z623,Z623⟩,⟨Z1448,Z5756,Z1448,Z1448⟩,⟨(R u62 Z2367 62),Z7272,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3328⟩,⟨⟨Z788,(R (R (R Z4990 u32 32) u96 96) u127 127),Z788,Z788⟩,⟨Z1731,(R Z6150 u104 104),Z1731,Z1731⟩,⟨Z2581,(R (R Z7499 u82 82) u116 116),Z2581,Z2581⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u96 96),Z5014,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1743,(R Z6214 u104 104),Z1743,Z1743⟩,⟨(R (R Z2608 u82 82) u116 116),(R (R Z7520 u82 82) u116 116),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩⟩,⟨⟨Z269,Z3754,Z269,Z269⟩,⟨(R (R Z1021 u92 92) u116 116),Z5275,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z6857,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),(R Z7792 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,(R Z4021 u76 76),Z440,Z440⟩,⟨Z1205,Z5572,Z1205,Z1205⟩,⟨Z2212,Z7064,Z2212,Z2212⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z4829 u32 32) u76 76) u96 96),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1464,Z5769,Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z7280,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,Z5082,Z885,Z885⟩,⟨(R Z1788 u36 36),Z6579,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z7606,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),Z3786,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R (R Z5343 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2033,Z6888,Z2033,Z2033⟩,⟨(R u117 Z2855 117),(R Z7840 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4451 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5612 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z7154,Z2236,Z2236⟩,Z3071⟩,⟨⟨Z689,(R (R Z4867 u76 76) u127 127),Z689,Z689⟩,⟨(R u62 Z1519 62),(R Z5810 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2423,Z7366,Z2423,Z2423⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z950,(R Z5164 u127 127),Z950,Z950⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6755,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2673,Z7667,Z2673,Z2673⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3833,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1118,(R Z5390 u109 109),Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6926,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2926 u116 116)⟩,⟨⟨Z545,(R Z4761 u76 76),Z545,Z545⟩,⟨(R u28 Z1349 28),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,Z7194,Z2261,Z2261⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z4893 u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R Z5852 u127 127),Z1579,Z1579⟩,⟨Z2472,(R Z7442 u116 116),Z2472,Z2472⟩,Z3449⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨(R u28 Z979 28),(R (R Z5237 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1930,(R Z6800 u82 82),Z1930,Z1930⟩,⟨(R (R u117 Z2769 117) u125 125),Z7770,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3874,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5497,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,(R Z7011 u104 104),Z2175,Z2175⟩,(R u121 Z2949 121)⟩,⟨⟨Z564,(R (R (R Z4786 u32 32) u76 76) u96 96),Z564,Z564⟩,⟨(R u28 Z1403 28),(R Z5709 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2319,Z7242,Z2319,Z2319⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z751 71),Z4977,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z6010 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7477 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5034 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),Z6318,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2613,(R (R Z7552 u82 82) u104 104),Z2613,Z2613⟩⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z6869 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z7812,Z2825,Z2825⟩⟩,⟨⟨Z459,(R Z4037 u76 76),Z459,Z459⟩,⟨Z1215,(R Z5586 u127 127),Z1215,Z1215⟩,⟨Z2220,Z7078,Z2220,Z2220⟩,(R u57 Z3030 57)⟩,⟨⟨Z653,(R (R (R Z4833 u32 32) u76 76) u96 96),Z653,Z653⟩,⟨Z1475,Z5781,Z1475,Z1475⟩,⟨Z2402,Z7289,Z2402,Z2402⟩,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,(R (R Z5117 u32 32) u96 96),Z924,Z924⟩,⟨(R u100 Z1793 100),Z6714,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2658,(R Z7618 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z3799,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R (R Z5347 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z6893,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2876 u127 127),(R (R Z7846 u104 104) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z503,(R Z4619 u127 127),Z503,Z503⟩,⟨(R u28 Z1291 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z7162,Z2240,Z2240⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z695,(R Z4871 u76 76),Z695,Z695⟩,⟨(R u126 Z1536 126),(R Z5818 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7383 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,Z5180,Z964,Z964⟩,⟨Z1893,Z6771,Z1893,Z1893⟩,⟨Z2681,(R Z7676 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),Z3840,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,(R (R Z5418 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R Z6941 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z551,(R Z4768 u76 76),Z551,Z551⟩,⟨Z1384,(R (R Z5636 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u100 Z2270 100),(R Z7202 u82 82),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4908 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5860,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2487,(R Z7456 u104 104),Z2487,Z2487⟩,Z3456⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3715,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z983,(R (R Z5242 u32 32) u96 96),Z983,Z983⟩,⟨Z1937,(R Z6816 u116 116),Z1937,Z1937⟩,⟨(R u62 Z2783 62),Z7779,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z7024,Z2186,Z2186⟩,(R u121 Z2961 121)⟩,⟨⟨Z602,(R Z4797 u76 76),Z602,Z602⟩,⟨(R u28 Z1410 28),Z5736,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2354 62),(R Z7260 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3318⟩,⟨⟨Z769,(R (R Z4982 u32 32) u96 96),Z769,Z769⟩,⟨(R u65 Z1701 65),Z6030,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7483,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5046 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z6427,Z1756,Z1756⟩,⟨Z2621,Z7582,Z2621,Z2621⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨(R Z1049 u53 53),(R Z5306 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1998,Z6873,Z1998,Z1998⟩,⟨Z2842,Z7829,Z2842,Z2842⟩⟩,⟨⟨Z473,(R (R Z4261 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1229 u96 96),(R (R Z5602 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2225,Z7103,Z2225,Z2225⟩,(R u57 Z3034 57)⟩,⟨⟨Z657,(R Z4852 u76 76),Z657,Z657⟩,⟨(R Z1497 u125 125),(R Z5790 u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2406,(R Z7302 u104 104),Z2406,Z2406⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3627,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R (R Z5121 u32 32) u96 96),Z940,Z940⟩,⟨(R u100 Z1799 100),(R Z6726 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2662 u116 116),Z7622,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5365 u109 109),Z1088,Z1088⟩,⟨(R Z2056 u36 36),Z6897,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2888⟩,⟨⟨Z518,(R Z4737 u76 76),Z518,Z518⟩,⟨Z1313,(R (R Z5622 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2245,(R Z7168 u116 116),Z2245,Z2245⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z701,(R (R Z4877 u76 76) u109 109),Z701,Z701⟩,⟨Z1553,(R (R Z5827 u109 109) u127 127),Z1553,Z1553⟩,⟨(R Z2452 u127 127),(R Z7388 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3682,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z5190,Z970,Z970⟩,⟨(R u117 Z1900 117),Z6781,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2691 u36 36),Z7712,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z3859,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6965,Z2151,Z2151⟩,(R u57 Z2939 57)⟩,⟨⟨Z555,(R Z4774 u76 76),Z555,Z555⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5641 u32 32) u96 96),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u100 Z2276 100),(R (R Z7213 u82 82) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z736 71),Z4927,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1605 u127 127),(R Z5867 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2505 u104 104),Z7462,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3471⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3722,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z987 28),Z5258,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1971 u104 104),Z6830,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2790 62),Z7783,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z405 1),Z3882,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z7030 u104 104),Z2194,Z2194⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z615,(R Z4807 u76 76),Z615,Z615⟩,⟨(R u28 Z1418 28),(R Z5746 u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u62 Z2362 62),Z7266,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3323⟩,⟨⟨Z780,(R (R Z4986 u32 32) u96 96),Z780,Z780⟩,⟨Z1717,Z6067,Z1717,Z1717⟩,⟨Z2567,(R Z7490 u82 82),Z2567,Z2567⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R (R Z5060 u32 32) u96 96),Z877,Z877⟩,⟨Z1777,Z6509,Z1777,Z1777⟩,⟨Z2634,Z7599,Z2634,Z2634⟩⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u117 Z1062 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2021 71),Z6884,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2850,(R (R Z7835 u104 104) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z486,Z4359,Z486,Z486⟩,⟨(R Z1233 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2232,Z7139,Z2232,Z2232⟩,(R u121 Z3058 121)⟩,⟨⟨Z677,(R Z4861 u76 76),Z677,Z677⟩,⟨(R u62 Z1507 62),Z5797,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2412,Z7337,Z2412,Z2412⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z944,(R (R (R Z5126 u32 32) u96 96) u127 127),Z944,Z944⟩,⟨(R u100 Z1853 100),Z6744,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2667,Z7637,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),Z3827,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1102,(R Z5382 u109 109),Z1102,Z1102⟩,⟨(R u57 Z2091 57),Z6908,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z2900 u64 64)⟩,⟨⟨(R Z540 u76 76),(R Z4749 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1341,Z1341⟩,⟨Z2252,Z7182,Z2252,Z2252⟩,(R u62 Z3183 62)⟩,⟨⟨Z705,(R Z4884 u76 76),Z705,Z705⟩,⟨(R Z1574 u32 32),(R Z5842 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,Z7414,Z2461,Z2461⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5222 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,Z6789,Z1924,Z1924⟩,⟨(R u117 Z2761 117),(R Z7721 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z361 71),Z3863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,Z6988,Z2162,Z2162⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z560 28),(R Z4778 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1396 28),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2291 u76 76),(R Z7225 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4951 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5962,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7468,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1002,Z5265,Z1002,Z1002⟩,⟨(R Z1976 u104 104),Z6850,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7787 u104 104),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3979 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5541 u127 127),Z1182,Z1182⟩,⟨Z2204,Z7047,Z2204,Z2204⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z625,(R Z4820 u76 76),Z625,Z625⟩,⟨Z1450,Z5759,Z1450,Z1450⟩,⟨(R u62 Z2368 62),(R Z7276 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3335⟩,⟨⟨Z799,Z5002,Z799,Z799⟩,⟨(R Z1735 u36 36),Z6158,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2582,(R Z7506 u82 82),Z2582,Z2582⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z5015,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1749 100),Z6222,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2610 u82 82) u116 116),(R Z7532 u82 82),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩⟩,⟨⟨Z270,Z3755,Z270,Z270⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R Z5277 u109 109),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6858 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),(R Z7794 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z452,(R Z4023 u76 76),Z452,Z452⟩,⟨(R Z1207 u32 32),Z5575,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,Z7073,Z2215,Z2215⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1469,Z5772,Z1469,Z1469⟩,⟨(R u126 Z2393 126),(R Z7281 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z5089 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1789 u36 36),(R Z6694 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2655,Z7612,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),Z3787,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1078,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1078,Z1078⟩,⟨Z2038,Z6889,Z2038,Z2038⟩,⟨Z2857,Z7841,Z2857,Z2857⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4457 u32 32) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1254 57),(R (R Z5614 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,(R Z7158 u104 104),Z2237,Z2237⟩,(R u28 Z3091 28)⟩,⟨⟨Z690,(R (R Z4868 u76 76) u109 109),Z690,Z690⟩,⟨(R u62 Z1520 62),Z5814,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2426,Z7367,Z2426,Z2426⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,Z5172,Z952,Z952⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6756,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2675,(R Z7673 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨(R Z1123 u82 82),(R (R Z5396 u109 109) u127 127),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u121 Z2117 121),Z6928,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z547,(R Z4762 u76 76),Z547,Z547⟩,⟨(R u28 Z1350 28),(R (R Z5632 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2264 u36 36),Z7196,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z716 7),(R Z4896 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z5854,Z1590,Z1590⟩,⟨(R Z2475 u64 64),Z7453,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3451⟩⟩,⟨⟨⟨Z162,Z3710,Z162,Z162⟩,⟨Z980,(R (R Z5238 u32 32) u96 96),Z980,Z980⟩,⟨Z1931,(R (R Z6801 u82 82) u104 104),Z1931,Z1931⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7774 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3875,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5501,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z7016,Z2177,Z2177⟩,(R u121 Z2951 121)⟩,⟨⟨(R u28 Z565 28),(R Z4789 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1404 28),Z5710,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2320,Z7257,Z2320,Z2320⟩,(R u126 Z3304 126)⟩,⟨⟨Z754,(R Z4978 u127 127),Z754,Z754⟩,⟨(R u65 Z1695 65),Z6018,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7478,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),(R Z6330 u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2616,(R Z7554 u82 82),Z2616,Z2616⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨(R Z1046 u53 53),Z5300,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z6870,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,(R Z7818 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z461,(R (R Z4138 u32 32) u96 96),Z461,Z461⟩,⟨Z1220,(R (R Z5598 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2222,Z7079,Z2222,Z2222⟩,(R u57 Z3031 57)⟩,⟨⟨Z654,(R (R (R Z4835 u32 32) u76 76) u96 96),Z654,Z654⟩,⟨Z1487,(R Z5782 u127 127),Z1487,Z1487⟩,⟨Z2403,(R Z7292 u116 116),Z2403,Z2403⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨Z926,(R (R Z5118 u32 32) u96 96),Z926,Z926⟩,⟨(R u100 Z1794 100),Z6716,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2659,Z7619,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),Z3800,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1083,(R (R Z5349 u32 32) u96 96),Z1083,Z1083⟩,⟨(R Z2053 u36 36),Z6894,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2878,(R Z7849 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z514,(R (R Z4645 u109 109) u127 127),Z514,Z514⟩,⟨(R u28 Z1299 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,(R Z7163 u104 104),Z2241,Z2241⟩,(R Z3120 u92 92)⟩,⟨⟨Z696,(R Z4874 u76 76),Z696,Z696⟩,⟨(R u126 Z1544 126),(R Z5821 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2449 u109 109),Z7384,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z5181,Z966,Z966⟩,⟨(R Z1894 u53 53),Z6773,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2684,Z7677,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z338 7),Z3841,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u82 82),(R Z5430 u127 127),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2131 u109 109),Z6942,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u28 Z552 28),(R Z4770 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1385,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1385,Z1385⟩,⟨Z2271,(R Z7206 u82 82),Z2271,Z2271⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z723 7),Z4915,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5861 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2501 u104 104),Z7457,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3458⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3716,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z984 28),(R (R Z5244 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1948,Z6821,Z1948,Z1948⟩,⟨(R u62 Z2786 62),(R Z7780 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z7025 u116 116),Z2187,Z2187⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z605,(R (R Z4798 u76 76) u127 127),Z605,Z605⟩,⟨(R u28 Z1414 28),Z5740,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2356 62),Z7261,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3319⟩,⟨⟨Z771,(R (R (R Z4983 u32 32) u96 96) u109 109),Z771,Z771⟩,⟨(R u65 Z1703 65),Z6031,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7484 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3583,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5050 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6469,Z1758,Z1758⟩,⟨Z2622,(R Z7586 u116 116),Z2622,Z2622⟩⟩,⟨⟨(R Z294 u69 69),Z3764,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1053 117),Z5310,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),(R Z6874 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2846 u53 53),(R Z7830 u116 116),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z476,(R (R Z4263 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1230 u96 96),(R (R Z5603 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2226,Z7112,Z2226,Z2226⟩,(R u121 Z3046 121)⟩,⟨⟨Z663,(R Z4853 u76 76),Z663,Z663⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5791 u109 109),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2407,(R Z7314 u82 82),Z2407,Z2407⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z5122 u32 32) u96 96),Z941,Z941⟩,⟨Z1817,Z6731,Z1817,Z1817⟩,⟨(R Z2663 u116 116),(R Z7630 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1090,Z5366,Z1090,Z1090⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,Z2890⟩,⟨⟨Z519,(R (R (R Z4738 u32 32) u76 76) u96 96),Z519,Z519⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R Z5623 u32 32) u96 96),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨Z2246,Z7169,Z2246,Z2246⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z702,(R (R Z4881 u76 76) u109 109),Z702,Z702⟩,⟨Z1565,(R Z5830 u109 109),Z1565,Z1565⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7405 u82 82),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5195 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u117 Z1903 117),Z6784,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2692 u36 36),(R Z7718 u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z342 7),Z3860,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,Z6976,Z2157,Z2157⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z556 28),(R Z4775 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u100 Z2279 100),Z7220,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u71 Z739 71),Z4935,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5868 u127 127),Z1659,Z1659⟩,⟨(R Z2506 u104 104),(R Z7463 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3729,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z988 28),(R Z5260 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1972 u104 104),Z6833,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2792 62),Z7784,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R Z7032 u116 116),Z2196,Z2196⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z620,(R Z4811 u76 76),Z620,Z620⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5752 u127 127),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2364 62),(R Z7267 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3325⟩,⟨⟨(R Z782 u32 32),(R (R Z4988 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1720,Z6110,Z1720,Z1720⟩,⟨Z2576,(R Z7492 u82 82),Z2576,Z2576⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,Z5067,Z879,Z879⟩,⟨Z1779,Z6511,Z1779,Z1779⟩,⟨Z2635,Z7602,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3780,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1067 117),Z5330,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2022 71),Z6885,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2851 u53 53),(R Z7836 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4369 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1234 u96 96),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2233,Z7141,Z2233,Z2233⟩,(R u121 Z3059 121)⟩,⟨⟨Z678,(R Z4862 u76 76),Z678,Z678⟩,⟨(R u62 Z1509 62),Z5800,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2413,Z7347,Z2413,Z2413⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,Z5151,Z945,Z945⟩,⟨(R u100 Z1859 100),Z6749,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2668,Z7654,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z3828,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,Z5383,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6911,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2904 u64 64)⟩,⟨⟨(R Z541 u76 76),(R (R Z4750 u76 76) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1343 28),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2254,(R Z7183 u104 104),Z2254,Z2254⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z707 7),(R Z4887 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1576 u32 32),Z5844,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2463,Z7417,Z2463,Z2463⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3694,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z5233,Z976,Z976⟩,⟨Z1925,(R Z6793 u82 82),Z1925,Z1925⟩,⟨(R u117 Z2764 117),Z7722,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z7003,Z2164,Z2164⟩,(R u57 Z2946 57)⟩,⟨⟨Z561,(R Z4782 u76 76),Z561,Z561⟩,⟨(R u28 Z1397 28),(R (R Z5650 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2310,Z7232,Z2310,Z2310⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z746 71),(R (R Z4953 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,Z5970,Z1680,Z1680⟩,⟨(R u121 Z2535 121),(R Z7474 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3489⟩⟩,⟨⟨⟨Z247,Z3737,Z247,Z247⟩,⟨(R (R Z1017 u82 82) u92 92),Z5266,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1977,Z6852,Z1977,Z1977⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7788 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3990 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,(R Z5543 u109 109),Z1195,Z1195⟩,⟨Z2207,Z7049,Z2207,Z2207⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z631,(R Z4824 u76 76),Z631,Z631⟩,⟨Z1455,(R Z5761 u109 109),Z1455,Z1455⟩,⟨(R u126 Z2386 126),Z7277,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3337⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5004 u109 109),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1739 100),(R Z6162 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2585,(R Z7513 u82 82),Z2585,Z2585⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5019,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1750 100),Z6313,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2611 u82 82),(R Z7533 u82 82),(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨Z271,Z3756,Z271,Z271⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R Z7796 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z453,(R Z4029 u76 76),Z453,Z453⟩,⟨(R Z1208 u32 32),(R Z5576 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2217,Z7076,Z2217,Z2217⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R (R Z4831 u32 32) u76 76) u96 96),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1470,Z5777,Z1470,Z1470⟩,⟨(R u126 Z2394 126),(R Z7283 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,(R (R Z5102 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1790 u36 36),(R Z6695 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2656,Z7614,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z310 7),Z3789,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R (R Z5345 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2044,Z6890,Z2044,Z2044⟩,⟨(R u117 Z2863 117),(R (R Z7844 u104 104) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z493,(R (R Z4461 u32 32) u96 96),Z493,Z493⟩,⟨Z1288,(R (R Z5615 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2238,Z7159,Z2238,Z2238⟩,(R Z3092 u64 64)⟩,⟨⟨Z692,(R Z4869 u76 76),Z692,Z692⟩,⟨(R u126 Z1533 126),(R Z5816 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2432,Z7371,Z2432,Z2432⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,(R Z5177 u127 127),Z954,Z954⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6758,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2677,Z7674,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),Z3837,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u82 82),Z5401,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u121 Z2119 121),Z6937,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2928 u104 104)⟩,⟨⟨Z548,(R Z4765 u76 76),Z548,Z548⟩,⟨Z1358,(R (R Z5633 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2267 u36 36),Z7198,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z4897 u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z5855,Z1591,Z1591⟩,⟨(R Z2477 u64 64),Z7454,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3712,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z981 28),(R (R Z5240 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1934,(R (R Z6804 u82 82) u116 116),Z1934,Z1934⟩,⟨(R (R u117 Z2771 117) u125 125),Z7776,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z386 u104 104),Z3876,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1158 71),(R Z5502 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,(R Z7022 u104 104),Z2183,Z2183⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z566 28),(R Z4792 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1408 28),Z5715,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2321,Z7258,Z2321,Z2321⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z758,(R (R Z4980 u32 32) u96 96),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z6022 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z7480 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z5042,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1754 100),(R Z6343 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2619,(R (R Z7555 u82 82) u116 116),Z2619,Z2619⟩⟩,⟨⟨Z291,Z3760,Z291,Z291⟩,⟨(R Z1047 u53 53),Z5301,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),Z6871,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z7822,Z2831,Z2831⟩⟩,⟨⟨Z462,Z4177,Z462,Z462⟩,⟨Z1221,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1221,Z1221⟩,⟨Z2223,(R Z7089 u82 82),Z2223,Z2223⟩,(R u57 Z3032 57)⟩,⟨⟨Z655,(R (R (R Z4836 u32 32) u76 76) u96 96),Z655,Z655⟩,⟨(R (R Z1495 u89 89) u125 125),Z5786,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2404,Z7298,Z2404,Z2404⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R (R (R Z5119 u32 32) u96 96) u109 109),Z935,Z935⟩,⟨(R u100 Z1796 100),Z6723,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2660 u116 116),Z7620,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3818,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1084,(R (R Z5350 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2054,Z6895,Z2054,Z2054⟩,⟨Z2884,(R Z7852 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z515,Z4667,Z515,Z515⟩,⟨(R u28 Z1300 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,(R Z7164 u104 104),Z2242,Z2242⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z699,(R (R Z4875 u76 76) u127 127),Z699,Z699⟩,⟨(R u126 Z1545 126),(R Z5823 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7385,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3424⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3670,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z968,Z5184,Z968,Z968⟩,⟨(R Z1895 u53 53),Z6775,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2689 u36 36),Z7699,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u82 82),(R (R Z5432 u32 32) u96 96),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2136,(R Z6953 u82 82),Z2136,Z2136⟩,(R u57 Z2936 57)⟩,⟨⟨Z553,(R (R (R Z4771 u32 32) u76 76) u96 96),Z553,Z553⟩,⟨Z1386,(R (R Z5638 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u100 Z2273 100),(R Z7209 u82 82),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z725 7),Z4921,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5862 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2502 u104 104),Z7458,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3469⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3718,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z985 28),(R (R Z5245 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1950,Z6823,Z1950,Z1950⟩,⟨(R u62 Z2787 62),Z7781,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z7026,Z2188,Z2188⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z609,(R Z4799 u76 76),Z609,Z609⟩,⟨(R (R u28 Z1415 28) u32 32),Z5741,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2358 62),Z7262,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3320⟩,⟨⟨Z773,(R (R Z4984 u32 32) u96 96),Z773,Z773⟩,⟨Z1706,Z6041,Z1706,Z1706⟩,⟨Z2560,(R Z7486 u116 116),Z2560,Z2560⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z859 u82 82) u89 89),Z5054,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1763,Z6470,Z1763,Z1763⟩,⟨Z2623,Z7597,Z2623,Z2623⟩⟩,⟨⟨(R Z295 u69 69),Z3775,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 Z1056 117),(R Z5312 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),(R Z6879 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2848 u53 53),Z7831,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z484,(R (R Z4317 u32 32) u96 96),Z484,Z484⟩,⟨Z1231,(R (R Z5605 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2228,Z7122,Z2228,Z2228⟩,(R u121 Z3047 121)⟩,⟨⟨Z664,(R Z4859 u76 76),Z664,Z664⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5794 u109 109),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2409,(R (R Z7318 u82 82) u116 116),Z2409,Z2409⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R (R Z5124 u32 32) u96 96),Z942,Z942⟩,⟨(R u100 Z1846 100),Z6733,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2664 u116 116),Z7631,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1092,Z5376,Z1092,Z1092⟩,⟨(R u57 Z2086 57),(R Z6899 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2897⟩,⟨⟨Z535,(R Z4744 u76 76),Z535,Z535⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2248,Z7173,Z2248,Z2248⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z703,(R (R (R Z4882 u76 76) u109 109) u127 127),Z703,Z703⟩,⟨Z1566,(R (R Z5831 u109 109) u127 127),Z1566,Z1566⟩,⟨Z2454,(R (R Z7406 u82 82) u104 104),Z2454,Z2454⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5198,Z973,Z973⟩,⟨(R u117 Z1909 117),Z6785,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2757 117),Z7719,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2159,Z6983,Z2159,Z2159⟩,(R u57 Z2942 57)⟩,⟨⟨Z557,(R (R Z4776 u76 76) u109 109),Z557,Z557⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5644 u32 32) u96 96),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u100 Z2282 100),Z7221,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3231⟩,⟨⟨(R u71 Z740 71),(R (R Z4939 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5872 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7464,Z2507,Z2507⟩,Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3732,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨(R Z1973 u104 104),Z6835,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7785 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z621,(R (R (R Z4813 u32 32) u76 76) u96 96),Z621,Z621⟩,⟨Z1447,Z5754,Z1447,Z1447⟩,⟨(R u62 Z2365 62),Z7269,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3326⟩,⟨⟨(R Z783 u32 32),(R (R Z4989 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1729,(R Z6114 u82 82),Z1729,Z1729⟩,⟨Z2579,(R Z7495 u82 82),Z2579,Z2579⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z5070,Z881,Z881⟩,⟨Z1782,Z6577,Z1782,Z1782⟩,⟨Z2639,(R Z7603 u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z305 7),Z3782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u69 69),(R (R Z5341 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2023 71),Z6886,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2852 117),(R Z7838 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4371 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),(R (R Z5610 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,Z7148,Z2234,Z2234⟩,(R u121 Z3060 121)⟩,⟨⟨Z680,(R Z4863 u76 76),Z680,Z680⟩,⟨(R u62 Z1510 62),(R Z5806 u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2415,Z7349,Z2415,Z2415⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z947,Z5158,Z947,Z947⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6750 u82 82),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2670,(R Z7658 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),Z3829,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1106,Z5388,Z1106,Z1106⟩,⟨(R u57 Z2100 57),(R Z6912 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2913⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4755 u32 32) u76 76) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1346 28),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2255,Z7184,Z2255,Z2255⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z710 7),(R (R Z4888 u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u32 32),Z5845,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2465,Z7428,Z2465,Z2465⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R Z5234 u127 127),Z977,Z977⟩,⟨Z1927,(R Z6795 u82 82),Z1927,Z1927⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7723 u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z7005,Z2166,Z2166⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z562 28),(R (R Z4783 u76 76) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1398 28),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2316,(R Z7233 u104 104),Z2316,Z2316⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z748 71),(R (R Z4966 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5974 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7475,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩⟩,⟨⟨⟨Z267,Z3739,Z267,Z267⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z5267 u127 127),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z6853,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),(R (R Z7789 u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u32 32),Z5549,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2209,Z7050,Z2209,Z2209⟩,Z3018⟩,⟨⟨(R Z646 u69 69),(R (R (R Z4827 u32 32) u76 76) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1459,(R Z5762 u109 109),Z1459,Z1459⟩,⟨(R u126 Z2388 126),(R Z7278 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3351⟩,⟨⟨(R Z806 u76 76),Z5005,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1740 100),Z6174,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2586,(R Z7514 u82 82),Z2586,Z2586⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34716 ok34716)
