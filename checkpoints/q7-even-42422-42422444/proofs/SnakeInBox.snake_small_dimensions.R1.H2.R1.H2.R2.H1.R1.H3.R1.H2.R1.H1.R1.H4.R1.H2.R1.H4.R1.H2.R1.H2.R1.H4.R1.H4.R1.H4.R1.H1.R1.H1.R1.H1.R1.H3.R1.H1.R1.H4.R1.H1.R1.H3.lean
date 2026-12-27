import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 8560172043696106668064) (lf 155653)) (node (lf 1035927981061849222) (lf 131951865233432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 126456723505254) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 8634103170363527299168) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 136349911810059) (lf 8560262136579375169606) (lf 9731940485)) (node (lf 132504104607889) (lf 1026943867054456856) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 1053947878135644214) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007267) (lf 1103503968992739416) (lf 2007267) (lf 2007267))) (node (node (lf 5704458261) (lf 12886040648) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719070564040734) (lf 123155772080200) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709958062240) (lf 1080980471687282772) (lf 123709958062240) (lf 123709958062240)) (node (lf 3482023) (lf 882795696045457444) (lf 3482023) (lf 3482023))) (node (node (lf 12819095707) (lf 128651921014870) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 125357211287592) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394278) (lf 1117024657037197384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 999917873659625560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3441023) (lf 8191327236412815376420) (lf 1335443)) (node (lf 15771984035) (lf 11543429144) (lf 15771984035) (lf 15771984035)) (node (lf 6107619411) (lf 981901278542774356) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 9371999957110039068772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695889) (lf 126452897726504) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 100066027552808) (lf 169328146415636) (lf 169328146415636)) (node (lf 1558297154224275482) (lf 981884780365398070) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8121147479) (lf 720657313366802452) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 131954281341040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 119857237147734) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 1144037463540351072) (lf 15504007363) (lf 15504007363)) (node (lf 3178773) (lf 999890385868931110) (lf 3178773) (lf 3178773))) (node (node (lf 123705863938193) (lf 1144034161180262490) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175256455500754599946) (lf 1008922871206674472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642341) (lf 8634085149367948017748) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424597) (lf 8191075026037589147668) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 119855827861528) (lf 1044936280029069354) (lf 11074117765)) (node (lf 3288719403) (lf 1144014369366392856) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1008926174841929818) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762097385646) (lf 134702926200894) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436088337) (lf 125355869110283) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 11544002646) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 8855446061760190873654) (lf 69825364451407) (lf 69825364451407)) (node (lf 1693419988264484952) (lf 747680010642702358) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1270031589404983306) (lf 126450682888203) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13356277955) (lf 1053968767111741542) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1080980466318344264) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 107764488667204) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 15906513093) (lf 1144034160575987752) (lf 15906513093) (lf 15906513093)) (node (lf 131957033582820) (lf 1080983764853276758) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342687) (lf 1071957876316946452) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9195012228) (lf 12886179975) (lf 1071975470918910040) (lf 9195012228)) (node (lf 16040452267) (lf 139646433034264) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1144039661221429348) (lf 1777753) (lf 1777753)) (node (lf 132507057856689) (lf 134702523777060) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 1116992773615976502) (lf 16644571321) (lf 16644571321)) (node (lf 1144036915530023070) (lf 116561118134344) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 69826438225983) (lf 936833394015862810) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86321998758028) (lf 1035944471588290644) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369543875) (lf 126455380754472) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777123) (lf 1026943867054456904) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309873) (lf 999906878543347780) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 1144042957273284714) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 100067101442102) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 8412724223781565628506) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391851) (lf 8560181045397803286550) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 828753601907441700) (lf 1106053)) (node (lf 57727112241189) (lf 12885229592) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206735) (lf 139650863038590) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574827) (lf 8855473106447699329120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293049477) (lf 11543052299) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320592) (lf 1035953265466703896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426767385) (lf 1026920777310076982) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023635) (lf 1103512766159634536) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 12886007894) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114341567) (lf 131951865233480) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 123158187999318) (lf 1859683) (lf 1859683)) (node (lf 3178765) (lf 972867688593031204) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 136348502523990) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 116553870278696) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1008922871206690900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 1071984263790706792) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 10470088715) (lf 891813892429758502) (lf 1089541)) (node (lf 130304007577771) (lf 131952938975256) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 1053958872580833364) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 9372063008604333998182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302663) (lf 136348502523944) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 10469687336) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1053942375477067830) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 101165002981396) (lf 8523800631) (lf 8523800631))) (node (node (lf 86871553228934) (lf 136352327884920) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 1026940572277702746) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 1144039662563606628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277079) (lf 891806193835098154) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821505680) (lf 1035951068658057312) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15772278987) (lf 1144030862041055272) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738601) (lf 8634103163766457532500) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359063) (lf 7305649324896429572116) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 126452897726488) (lf 1071964475802632260) (lf 13221798021)) (node (lf 3154468903) (lf 125357211287576) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 1080983768879988826) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856716849) (lf 134704671031384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 128654404313194) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 126455381196902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 8855464076158700388406) (lf 123710025195727) (lf 123710025195727)) (node (lf 136905775456473) (lf 882787999464062998) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 131950724382792) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 1144042958682570858) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 123151745466440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 118759604944984) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 1053968765970890854) (lf 15235080355) (lf 15235080355)) (node (lf 129756332376260) (lf 1035953265466703912) (lf 129756332376260) (lf 129756332376260)) (node (lf 1925227) (lf 1035951066443415638) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 8560262109091584475156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 116558702633044) (lf 7674737355146901635140) (lf 106507)) (node (lf 1450033) (lf 1053958868151468056) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 1144040760733057126) (lf 48934106603545) (lf 48934106603545)) (node (lf 1085498367919587504) (lf 1103512761596231716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 10403094675) (lf 10403094675)) (node (lf 12013887643) (lf 12886179926) (lf 12013887643) (lf 12013887643)) (node (lf 53332689952801) (lf 125357211287624) (lf 53332689952801) (lf 53332689952801)) (node (lf 1720444884026638398) (lf 792721504474628128) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228128799) (lf 1080980467862077524) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 139649520484392) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777095) (lf 1035953265466703944) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 972886380290703430) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 1008906383632629814) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690218) (lf 9150593986731289870426) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3244399) (lf 8191327228716233981974) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 891813892295540772) (lf 1597573)) (node (lf 1333122667058085924) (lf 125351036780568) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15101206673) (lf 123156845822024) (lf 15101206673) (lf 15101206673)) (node (lf 110620845065368920025317422) (lf 9371999954911015813216) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 12885229579) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 450611) (lf 1144039658134208536) (lf 450611) (lf 450611)) (node (lf 136354476007636) (lf 1144014369366540342) (lf 136354476007636) (lf 136354476007636)) (node (lf 1728691) (lf 882782501905924108) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 123158187999243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 981901277469032532) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806307) (lf 1008926176184107098) (lf 6778806307) (lf 6778806307)) (node (lf 3293453) (lf 765703205245239334) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164884619280) (lf 1035947770123173978) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57730333745223) (lf 125351037042728) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 1117009263874195540) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457353) (lf 828753600296828940) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 10470088728) (lf 999900283486847014) (lf 2483200005)) (node (lf 130304007577765) (lf 100060390408216) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 119858310889558) (lf 1744981) (lf 1744981)) (node (lf 140203773485263) (lf 9372063014101892137072) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695903) (lf 12886311047) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 126454307012648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 8265123229802647207990) (lf 122060489179290) (lf 122060489179290)) (node (lf 17114800375) (lf 909808497716707348) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768341) (lf 9060401224) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115624272032) (lf 1144034162589548634) (lf 106115624272032) (lf 106115624272032)) (node (lf 1603338648727339044) (lf 1144042961098489962) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162395) (lf 882802293115224112) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 126450683002920) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129453998121) (lf 8855491114249139077204) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539287) (lf 828753600833699860) (lf 3539287) (lf 3539287)))) (node (node (node (lf 319495) (lf 131948911722507) (lf 1071965575314260038) (lf 319495)) (node (lf 7449468967) (lf 116553870278680) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1035951071141085280) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792259289136) (lf 1103472078591655956) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14026940553) (lf 139649520484363) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 139649520730238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 8855473083357955145782) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121531563521933528) (lf 972859992011636758) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8043492070650799079562) (lf 139647037456456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 100067101294632) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 131948912230472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522857) (lf 891817188951375934) (lf 3522857) (lf 3522857))) (node (node (lf 1351717) (lf 1117019160485757030) (lf 1351717) (lf 1351717)) (node (lf 129756332327052) (lf 1053968763756265512) (lf 129756332327052) (lf 129756332327052)) (node (lf 1630363545429098570) (lf 1035953265466703958) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 7969714098252183502870) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155211) (lf 125354795655268) (lf 8191291225207982391364) (lf 1155211)) (node (lf 11216124826914795094032) (lf 123151745466392) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882121) (lf 1117024660526923888) (lf 66526426882121) (lf 66526426882121)) (node (lf 974947) (lf 134702926594110) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 11946770586) (lf 126456723374182) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457250336) (lf 136352327729224) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 140204243271902) (lf 936836692550746144) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228112407) (lf 119855827861590) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 1008906378532012072) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 1144039658134208584) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 936859782294929482) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 100066027552792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 1116992774689718326) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 9371981937213971415130) (lf 16175177963) (lf 16175177963)) (node (lf 3375473) (lf 972878684917268506) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 7969885242734605287460) (lf 1597575)) (node (lf 11611234467) (lf 139646432772120) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 131952938975304) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 8855473108646722584676) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 9060401192) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 1117024657037197336) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 8634031089679745056822) (lf 1794139) (lf 1794139)) (node (lf 2007253) (lf 999876092217769996) (lf 2007253) (lf 2007253))) (node (node (lf 47830433718291) (lf 126456723202150) (lf 47830433718291) (lf 47830433718291)) (node (lf 17114325175) (lf 1053958871507091540) (lf 17114325175) (lf 17114325175)) (node (lf 15772459235) (lf 1117012567241195610) (lf 15772459235) (lf 15772459235)) (node (lf 3244303) (lf 891803994811842598) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 1080983766396960858) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333810761) (lf 136347495497768) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243881) (lf 8855419056655101018196) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211601) (lf 828744804740546580) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 12886007832) (lf 7969885243834116915238) (lf 10000343173)) (node (lf 1062946280693907620) (lf 1035927976698888216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531270608053633044) (lf 128654404042838) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762366017742) (lf 134701315588134) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214731789) (lf 11543429127) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 100067102130230) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701915) (lf 9371927874227233570870) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783927) (lf 1044916486538067988) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573015638421454868) (lf 123154362794056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033730115) (lf 1035953269090599012) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 1008922871206674504) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178785) (lf 972874285662797872) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 1035953265466703883) (lf 6644097059) (lf 6644097059)) (node (lf 14027415693) (lf 1008926169741606952) (lf 14027415693) (lf 14027415693)) (node (lf 136905372803303) (lf 9372026969911710318676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473755) (lf 891813891221798932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 139647037456408) (lf 1044949475108126800) (lf 1368199)) (node (lf 12819243183) (lf 125351037042712) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907479) (lf 1144037462198173792) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192074449) (lf 1103486372645683226) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 954863185621057590) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1008906382558887990) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 9150639002936354357302) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 2007277) (lf 747682209665957914) (lf 2007277) (lf 2007277))) (node (node (lf 88521223348365) (lf 1008922873824018516) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 11543429160) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1026940568519524424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309867) (lf 891820487486259268) (lf 3309867) (lf 3309867))) (node (node (lf 125905692565667) (lf 1080992560946429963) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 1144042956669141032) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245347) (lf 1080992560946430038) (lf 131407546245347) (lf 131407546245347)) (node (lf 3408231) (lf 972878684648833046) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155085) (lf 128653330538602) (lf 8560289157077627813956) (lf 1155085)) (node (lf 132504104607919) (lf 1008926169741606936) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 954868686333313078) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 1103509465208782916) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1144014369970962486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 139650862907518) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025179297) (lf 1008922877649223764) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 747687707224096804) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 125351037157387) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 12885491752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 1144040757645852744) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277119) (lf 972891877848842320) (lf 3277119) (lf 3277119))) (node (node (lf 127005875298467) (lf 123155772080152) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 12886310998) (lf 16040845519) (lf 16040845519)) (node (lf 16175177957) (lf 9150666044325327929434) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 1044936279357980704) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286739) (lf 3473779) (lf 7969885240535582031904) (lf 286739)) (node (lf 1035927981531652230) (lf 136349911810072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192777) (lf 128655746760810) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 8855464099248444571744) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 139648446816382) (lf 8560262142076933308496) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1053965465221333016) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 1080969475899916342) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007251) (lf 1103509466550960216) (lf 2007251) (lf 2007251))) (node (node (lf 10182981044251920580612) (lf 116561118134279) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953575607) (lf 125354795368520) (lf 12953575607) (lf 12953575607)) (node (lf 123709957996704) (lf 1117009268706312276) (lf 123709957996704) (lf 123709957996704)) (node (lf 3514795) (lf 891802895300214820) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 131950455947350) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250566) (lf 128655746220072) (lf 126457663250566) (lf 126457663250566)) (node (lf 8781695141208057757862) (lf 1144046255204073544) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195205) (lf 1044953869933412440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3473791) (lf 828759099599880230) (lf 1597587)) (node (lf 8633859947400709554314) (lf 123156845821976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 1008922876307046484) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058063) (lf 9150666049822886068324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302667) (lf 126453166161960) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 12886179880) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 1008906378532274230) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8121147447) (lf 738671711876317204) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 131954281152523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9371810785588483047582) (lf 125354795368534) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 1053967670016032868) (lf 15504007331) (lf 15504007331)) (node (lf 3227925) (lf 1044926382142717990) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454621) (lf 1144034160575987723) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175328513094792527882) (lf 1026937269984591912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454227529) (lf 8855446078252865290324) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473749) (lf 828752501322055700) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 123154362794008) (lf 7305766433879904206896) (lf 13221601413)) (node (lf 3288719399) (lf 12885491736) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1026940573351444570) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372022478413690945710) (lf 134703328854084) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436219409) (lf 126455380754443) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 119858311430234) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451359) (lf 9150593966940080570422) (lf 69825364451359) (lf 69825364451359)) (node (lf 206716307161192) (lf 765694409152217110) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10404368998033136959498) (lf 126453166161992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 1117019161895043174) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1117009263874179144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211559) (lf 108864000294982) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 1117018059967332363) (lf 15235063971) (lf 15235063971)) (node (lf 14027366541) (lf 1035951066443415592) (lf 14027366541) (lf 14027366541)) (node (lf 136355080093924) (lf 1117012562409111638) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408225) (lf 7969849205141493235732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9664798854) (lf 12886179851) (lf 1044957171689521246) (lf 9664798854)) (node (lf 12819226791) (lf 116554004594712) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1053968768185483366) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057660081) (lf 1103486373316771876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422740499) (lf 1008906378532012043) (lf 3422740499) (lf 3422740499)) (node (lf 12819259563) (lf 1144014371380248630) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 12885606472) (lf 1843297) (lf 1843297)) (node (lf 1720444884563640414) (lf 1044919785072951322) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87971467526284) (lf 1035944469373550603) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182403) (lf 128654404042792) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 1053965465221333064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375413) (lf 1044942874817134660) (lf 3375413) (lf 3375413))) (node (node (lf 125355399856260) (lf 1144042956669141003) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 954863188104085558) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 8486511200076538052698) (lf 131407411962027) (lf 131407411962027)) (node (lf 3441003) (lf 7969930271034297679894) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7969741127546529169444) (lf 1138821)) (node (lf 57727649128487) (lf 4832165912) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948559) (lf 116559775957064) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574823) (lf 9150621011627589025888) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537246853) (lf 11543863336) (lf 10537246853) (lf 10537246853)) (node (lf 1080969475564880016) (lf 1053967664244621336) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136904298930389) (lf 1053942375476953142) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023603) (lf 666609719791747084) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 12885606411) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 136349911810120) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 125357211287638) (lf 6913040483) (lf 6913040483)) (node (lf 3195149) (lf 999889286357303332) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 139647037456470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 5771952168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1026937269984608340) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 6272586616372495335436) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 909828290939273254) (lf 1409392645)) (node (lf 95119232770189) (lf 136350985551896) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1080980470345105492) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485287) (lf 9150666053121420951658) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433735) (lf 136347495235595) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 119857237147688) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 1080963973643943990) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 855765302188163092) (lf 7986798679) (lf 7986798679))) (node (node (lf 100065692762246) (lf 139650862661643) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288670369) (lf 1053962170041974874) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 1117019164310962278) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 972870987127914538) (lf 3408153) (lf 3408153))) (node (node (lf 8265006124671624773776) (lf 1035951066443415563) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698504387) (lf 119852807929896) (lf 14698504387) (lf 14698504387)) (node (lf 57731139051561) (lf 8855464092651374805076) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408215) (lf 7674584206371291693076) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 126450682494987) (lf 972886383511928902) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 128655746220056) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 1117012565899018330) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 62129454063665) (lf 134705073684574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 131952938975243) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 128654404452458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 9150611981338590085174) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905775456441) (lf 891795198718820374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 136347495497735) (lf 14698127515) (lf 14698127515)) (node (lf 14161600707) (lf 1117024659453182064) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 125351037157448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408169) (lf 122058139828318) (lf 3408169) (lf 3408169))) (node (node (lf 12013887651) (lf 1080990363466727526) (lf 12013887651) (lf 12013887651)) (node (lf 114362766885004) (lf 1080989262411497512) (lf 114362766885004) (lf 114362766885004)) (node (lf 61030076801099) (lf 1080987063388209238) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 6125012669280108625942) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 10470088790) (lf 7969885260326791331908) (lf 221195)) (node (lf 62125695688745) (lf 1080980466318344216) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287348809) (lf 1080992564973011050) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367919390896) (lf 134702523793446) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 1035927979182309430) (lf 12013707411) (lf 12013707411)) (node (lf 12752142506) (lf 119859653607514) (lf 12752142506) (lf 12752142506)) (node (lf 53332287299617) (lf 126456722931784) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310388959) (lf 101165808287776) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 105565330522152) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 1053967664244621384) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 999907978054975558) (lf 3522869) (lf 3522869))) (node (node (lf 30239724216359) (lf 1144050653250650123) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966989007) (lf 1026920782142144566) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458493610) (lf 9371954915616207143002) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3285391) (lf 8560289131788860375062) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 999900283352629284) (lf 1138823)) (node (lf 1400875) (lf 128649974317080) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 125355869110344) (lf 16174948497) (lf 16174948497)) (node (lf 110621361578709332567638062) (lf 9150666047623862812768) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647179) (lf 9060286504) (lf 647179) (lf 647179)) (node (lf 1499315) (lf 1080990361923141656) (lf 1499315) (lf 1499315)) (node (lf 16644776148) (lf 954863182332723254) (lf 16644776148) (lf 16644776148)) (node (lf 1108019663920054450) (lf 891789701160681484) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558702747780) (lf 125357211287559) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117023) (lf 1008922875233304660) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181492323) (lf 1026940574693621850) (lf 7181492323) (lf 7181492323)) (node (lf 3326221) (lf 792724803009511462) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455674384) (lf 1035947767908483083) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933703852101) (lf 126450682888232) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 8412697198885266473044) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195211) (lf 972878683977744396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 9060024344) (lf 1044936279760633894) (lf 4630683653)) (node (lf 130304007577741) (lf 100061329932312) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 123156845822038) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485231) (lf 134700107628564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695919) (lf 12886310923) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 128653330300968) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 8412697182392592056374) (lf 120410617757850) (lf 120410617757850)) (node (lf 16712130791) (lf 936830095480979476) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346069) (lf 5771952139) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624206496) (lf 1026943870812586080) (lf 106115624206496) (lf 106115624206496)) (node (lf 13134550210374361710628) (lf 1144046259633373296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195163) (lf 891809492369981488) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 1117015860944044043) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 128649974693928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 9150639019429028773972) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 7969741118750436147220) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 136348502523928) (lf 972888582535184458) (lf 581639)) (node (lf 7449600047) (lf 5771952152) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 1053965469650600032) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192107241) (lf 134702523645972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879587985) (lf 105565331185718) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 105565331357750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612367) (lf 9150620988537844842550) (lf 140202699612367) (lf 140202699612367)) (node (lf 1121531563521933496) (lf 999881589775908886) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223397525) (lf 116557292945492) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 12886310952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 136347495612488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195179) (lf 936853185225162814) (lf 3195179) (lf 3195179))) (node (node (lf 6778298403) (lf 1117019159478976523) (lf 6778298403) (lf 6778298403)) (node (lf 5436465227) (lf 1080990361923141672) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545429098538) (lf 1144039658134208598) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 7010501420816051503126) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1269899) (lf 125354795368459) (lf 8560226106682844512324) (lf 1269899)) (node (lf 1369155862660497424) (lf 126450683002904) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106505241) (lf 1144046258291196016) (lf 48934106505241) (lf 48934106505241)) (node (lf 974931) (lf 134704671424600) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1080963975456096310) (lf 14161207443) (lf 14161207443)) (node (lf 104465551409306) (lf 128655746629738) (lf 104465551409306) (lf 104465551409306)) (node (lf 12986944728738332016672) (lf 139650862661704) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 140204243271870) (lf 972865489569775648) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375596055) (lf 123154362794070) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 1026920777309929512) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 1053968763756265544) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522871) (lf 972888579313958986) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 12886179864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 1144014372453990454) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 8855491117547673960538) (lf 15906726117) (lf 15906726117)) (node (lf 3408241) (lf 7010501426313609642016) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 8560181053094384680996) (lf 1204363)) (node (lf 15772000427) (lf 100067101294616) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 136350985551944) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 9150621013826612281444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187975) (lf 123154362794024) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 1144046255204073496) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 8855392018564662329398) (lf 52232909905995) (lf 52232909905995)) (node (lf 2023543) (lf 1044912088491556876) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 126456722931723) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 1080980469271363668) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 1144034165005467738) (lf 15369789635) (lf 15369789635)) (node (lf 3260687) (lf 909818393321357350) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 1117012563415990362) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101460473106039095364) (lf 139646433034280) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 66527500755017) (lf 9150566961834990714964) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342673) (lf 7969669061156398088212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 9060286488) (lf 8781587019075087368230) (lf 11074084997)) (node (lf 1062946280693907596) (lf 1053942375476805656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522401300) (lf 131952938975318) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372026984762366017710) (lf 134701584023594) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473613) (lf 11543830614) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 12886311068) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 8412724203990356328502) (lf 69825498701911) (lf 69825498701911)) (node (lf 16577781943) (lf 1071938084302340116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056276323049494) (lf 125353386082376) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 5033746499) (lf 1053967667600113764) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1026937269984591944) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211553) (lf 999895883427070000) (lf 3211553) (lf 3211553))) (node (node (lf 3422904355) (lf 1035953267949748324) (lf 3422904355) (lf 3422904355)) (node (lf 15906463941) (lf 1053962166686400552) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803301) (lf 9372062998708729348180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490139) (lf 936849887495585812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 11544002695) (lf 1071971072872398928) (lf 1630343)) (node (lf 16040468655) (lf 128649974579224) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 1053967668673855588) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074417) (lf 1103492969715548186) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 100064618528822) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1026920781068402742) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621479582) (lf 9371999931821271629878) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1999084) (lf 101165405634586) (lf 1999084) (lf 1999084))) (node (node (lf 720662262378037388) (lf 1008922871206674443) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868501719538221060) (lf 119858310889512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 65427854647335) (lf 1053962166686400584) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178801) (lf 909834885995774020) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565637) (lf 1117021359509012586) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1117024657037197352) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245323) (lf 1117021358502264918) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424615) (lf 999900282413105174) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1206973497100812292) (lf 128653330300939) (lf 7969930297422576746566) (lf 1206973497100812292)) (node (lf 106114751766673) (lf 1053962166686400536) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 105565330784310) (lf 53332287332377) (lf 53332287332377)) (node (lf 679987) (lf 1103509465343000646) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 12885491719) (lf 1220629) (lf 1220629)) (node (lf 1432179319744348190) (lf 116558702215240) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025113761) (lf 1026937276158738516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195139) (lf 765702105733611556) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 126452897726550) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 116561118134312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 1080992560946430024) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309887) (lf 999913475613114448) (lf 3309887) (lf 3309887))) (node (node (lf 127005875364007) (lf 125354795368472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 119859653738586) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 9372026973210245202010) (lf 1974509) (lf 1974509)) (node (lf 3506545) (lf 7674728328156437577760) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 548883) (lf 3506547) (lf 8560181050895361425440) (lf 548883)) (node (lf 8486322024707295297670) (lf 139648446742552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502259728) (lf 131954281644144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1957999) (lf 9150612004428334268512) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 139648446742539) (lf 8781650092559614853200) (lf 10537279629)) (node (lf 1080969475564880044) (lf 1117015860944044056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287234073) (lf 954863182198407222) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007219) (lf 1103509466953613406) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 116561118134283) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575599) (lf 126454307012680) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976446263456) (lf 1144030866470584404) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 909817293809729572) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 131948912230411) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 131954281152552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 1144050653250650184) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 1071975467697684568) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3506559) (lf 855785095410728998) (lf 1597603)) (node (lf 97318390292645) (lf 125355869110296) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1026937274816561236) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 9150639029324633423974) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433739) (lf 131950455947304) (lf 1433739) (lf 1433739)) (node (lf 34638307680279) (lf 10469572648) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558295504352788506) (lf 1026920777310191670) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800679) (lf 747678911131074580) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 136352327852152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 128653330301014) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 1080989267780304996) (lf 15772442819) (lf 15772442819)) (node (lf 3211543) (lf 1071947979906990118) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 1026943867054456839) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198019) (lf 1080980466318344232) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227497) (lf 9150593983432754987092) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490133) (lf 7010501419716539875348) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 123151744958475) (lf 972881985465417790) (lf 11074183301)) (node (lf 4228259887) (lf 116561118134296) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109380) (lf 1035947772606201946) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1974385) (lf 134703463071814) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 128654404280426) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 123156846313568) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424395685918) (lf 9371954895824997842998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 206716307161176) (lf 792716006916489238) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671595675) (lf 128651921014856) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 1080992563899269226) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1144030862041055304) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227943) (lf 111063023550538) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 1144039658134208523) (lf 11476983971) (lf 11476983971)) (node (lf 15906513037) (lf 1080987063388209192) (lf 15906513037) (lf 15906513037)) (node (lf 136355549880550) (lf 1144034160575987798) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440993) (lf 8191291198819703324692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9664798852) (lf 12886179979) (lf 1071984267011932264) (lf 9664798852)) (node (lf 16040452263) (lf 1008922871206674456) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 1080990365949755494) (lf 48934106603593) (lf 48934106603593)) (node (lf 132506789224625) (lf 1103503965503078436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570224147) (lf 1026920779659116598) (lf 5570224147) (lf 5570224147)) (node (lf 12819259547) (lf 12886179912) (lf 12819259547) (lf 12819259547)) (node (lf 53332690018385) (lf 119859653066824) (lf 53332690018385) (lf 53332690018385)) (node (lf 1720444884563640382) (lf 738678308946083872) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 1053958870097805396) (lf 2214846491) (lf 2214846491)) (node (lf 15369674949) (lf 131952938975272) (lf 15369674949) (lf 15369674949)) (node (lf 128108608643239) (lf 1117015860944044104) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391797) (lf 909835985507401798) (lf 3391797) (lf 3391797))) (node (node (lf 1026915284114751620) (lf 1117024658043895920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 100067101556790) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 8634085152666482901082) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457387) (lf 8560226081394077073430) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 7305703376888051138596) (lf 1204357)) (node (lf 57727649128485) (lf 116553870016536) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353743) (lf 11543429192) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324327) (lf 9371981940512506298464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11610988677) (lf 100064618266664) (lf 11610988677) (lf 11610988677)) (node (lf 1080969475564863632) (lf 1080989262411497496) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136354476007636) (lf 1080963973643829302) (lf 136354476007636) (lf 136354476007636)) (node (lf 1859795) (lf 747674513084563468) (lf 1859795) (lf 1859795))) (node (node (lf 116558702747794) (lf 119859653066763) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372703) (lf 139648446742600) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 128655746220118) (lf 7181475939) (lf 7181475939)) (node (lf 3244301) (lf 1044925282631090212) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1008926169741606923) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 119852807815208) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243941) (lf 1053958868151484500) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 8781343810401557757964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 9060401163) (lf 936849888703545382) (lf 2483134469)) (node (lf 130303739125901) (lf 139649520484376) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 1117009267364134996) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994831) (lf 9372026982006338224234) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 139646432772107) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 123155772080168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 1116992771199778870) (lf 122060489244874) (lf 122060489244874)) (node (lf 7986798647) (lf 882786899952435220) (lf 7986798647) (lf 7986798647))) (node (node (lf 100066162565254) (lf 116557292929096) (lf 100066162565254) (lf 100066162565254)) (node (lf 869299194036617376) (lf 1080983767806247002) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531981545509) (lf 1080992566315188330) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424537) (lf 1044928581165973546) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079184) (lf 1053965467167572064) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772246211) (lf 123151745466408) (lf 15772246211) (lf 15772246211)) (node (lf 66528037642313) (lf 9150611997831264501844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424599) (lf 7969732111551181389844) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 126453166161944) (lf 999907981276201030) (lf 1105927)) (node (lf 7449468971) (lf 131954281152536) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1144034163663290458) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792662138960) (lf 134705744773224) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805715081) (lf 136350985551883) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 131952939335792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 9371972910223507357750) (lf 123710025195679) (lf 123710025195679)) (node (lf 136905775325369) (lf 909809597228335126) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698143899) (lf 136348502523976) (lf 14698143899) (lf 14698143899)) (node (lf 15235342531) (lf 1144046257217454192) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 126450683002952) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 127555697967208) (lf 3424553) (lf 3424553))) (node (node (lf 15235113123) (lf 1080990361923141643) (lf 15235113123) (lf 15235113123)) (node (lf 129756332376204) (lf 1117018059967332392) (lf 129756332376204) (lf 129756332376204)) (node (lf 61030076604459) (lf 1117015860944044118) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 6125039690877872898070) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 123155772399712) (lf 8560181070686570725444) (lf 352267)) (node (lf 62125695639569) (lf 1117009263874179096) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769431) (lf 1117021361992040554) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367650955440) (lf 1103509463195516966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 1053942377423388726) (lf 14161191059) (lf 14161191059)) (node (lf 12752142490) (lf 123158188490848) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401457315920) (lf 128655746220104) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310257855) (lf 882793497022201888) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 100060390408232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805324288199) (lf 1080989262411497544) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 1044943974328762438) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 10469310488) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040730831) (lf 1053942379906416694) (lf 16040730831) (lf 16040730831)) (node (lf 1062978719843958954) (lf 9371972930014716657754) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3309935) (lf 6125039693076896153626) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1044936279626416164) (lf 1204359)) (node (lf 1342097980609806346) (lf 131948911853592) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132506252353681) (lf 126455380754504) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332299202606) (lf 9372026976508780085344) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647215) (lf 9328721960) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 1117019159478976536) (lf 12282388643) (lf 12282388643)) (node (lf 16644833497) (lf 8412670160794827784246) (lf 16644833497) (lf 16644833497)) (node (lf 2040053) (lf 936825697434468364) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 125357211574372) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 1026937273742819412) (lf 12819292335) (lf 12819292335)) (node (lf 7181459491) (lf 1053962172457893978) (lf 7181459491) (lf 7181459491)) (node (lf 3162383) (lf 101166210940966) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 1053962168632688730) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874309) (lf 128649974579240) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 8486484175180238897236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244363) (lf 8560226075896518934540) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 11543830552) (lf 1071957877524906022) (lf 4630814725)) (node (lf 130303739076749) (lf 1008906378532012056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522516036) (lf 125355869110358) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773452495) (lf 134700241846294) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581133446) (lf 11543830600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 131951865233448) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 8634058111277509328950) (lf 1826911) (lf 1826911)) (node (lf 16712130743) (lf 972858892500008980) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233367) (lf 9328836680) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115221553312) (lf 1035951070067343456) (lf 106115221553312) (lf 106115221553312)) (node (lf 1603336999258325028) (lf 1144050657679884408) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277083) (lf 909823890879496240) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1144037459715145824) (lf 2886000675) (lf 2886000675)) (node (lf 14027415749) (lf 131948912230440) (lf 14027415749) (lf 14027415749)) (node (lf 132506789404901) (lf 9371999948313946046548) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391835) (lf 7969786154746709934100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 136347495104523) (lf 1044946176573243466) (lf 1122439)) (node (lf 11879702699) (lf 119852807815192) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1080987067414872160) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107217) (lf 134702523662358) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027071633) (lf 105565330522123) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184567) (lf 100066027700278) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612319) (lf 9371981917422762115126) (lf 140202699612319) (lf 140202699612319)) (node (lf 1121531563521802424) (lf 1044917586049695766) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397517) (lf 981901276328181844) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 11543314472) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 139646433149000) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244331) (lf 972881982244192318) (lf 3244331) (lf 3244331))) (node (node (lf 6778331173) (lf 1117019160754192486) (lf 6778331173) (lf 6778331173)) (node (lf 5436465223) (lf 1117019159478976552) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545428901930) (lf 1080990361923141718) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 8191093041535610290198) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1400971) (lf 126454307012619) (lf 8191327254005001420868) (lf 1400971)) (node (lf 106114751783085) (lf 136347495612440) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 1144050656337707128) (lf 66526426882073) (lf 66526426882073)) (node (lf 974899) (lf 134705745166440) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 131954281513072) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 116561118150740) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204243140798) (lf 999887087334047776) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375858207) (lf 123151745466379) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1080963973643681832) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 1080990361923141704) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211583) (lf 999910177078231114) (lf 3211583) (lf 3211583))) (node (node (lf 88859811120685952352403462) (lf 10469572632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 12886310984) (lf 14966972615) (lf 14966972615)) (node (lf 1941739) (lf 9150639022727563657306) (lf 1941739) (lf 1941739)) (node (lf 3441009) (lf 8191093047033168429088) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 8191291207615796346916) (lf 1335435)) (node (lf 11745452195) (lf 12886310936) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 139649520484424) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090831) (lf 8855491123045232099428) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302673) (lf 125351036780555) (lf 1302673) (lf 1302673)) (node (lf 417829) (lf 1144050653250650136) (lf 417829) (lf 417829)) (node (lf 52232909840411) (lf 9150539923744552026166) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523817079) (lf 1071933686255829004) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836387863) (lf 128655746220039) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 1117009266290393172) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 1053965470992777312) (lf 15369789603) (lf 15369789603)) (node (lf 3293455) (lf 936839991085629478) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454623) (lf 1117012562409111563) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098593321030) (lf 116554004594728) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500754985) (lf 9371927890719907987540) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375445) (lf 8559964871516177481748) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 116557292929048) (lf 8191327237512327004198) (lf 13221568645)) (node (lf 1062944631225090188) (lf 1080963973643681816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 136350985551958) (lf 119311307530437) (lf 119311307530437)) (node (lf 8855513644349823500462) (lf 134701986676784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957261) (lf 11543863382) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 11544002632) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 8486511180285328752694) (lf 69825498701855) (lf 69825498701855)) (node (lf 1144050661371723958) (lf 720658412878430230) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1261056276323049492) (lf 125353654517832) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 5570617411) (lf 1080989265364385892) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132901) (lf 1035944469373550664) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 1044931879700856880) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 1053967664244621323) (lf 11208532131) (lf 11208532131)) (node (lf 13624713357) (lf 1080983764853276712) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 1026940568519524438) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211615) (lf 972878684514615316) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79174032212100) (lf 11544002699) (lf 999917876880851032) (lf 79174032212100)) (node (lf 11745452199) (lf 131948912115736) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 1080989266438127716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 1103500666699710496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 100061329932299) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 1053942378832674870) (lf 16644513974) (lf 16644513974)) (node (lf 9371954918371161129118) (lf 9150666024534118629430) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 882790198487318554) (lf 2089087) (lf 2089087))) (node (node (lf 87971467575444) (lf 1008922874092453972) (lf 87971467575444) (lf 87971467575444)) (node (lf 11953940559313576148996) (lf 123156845821992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 1117012562409111624) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 936856483760046148) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 1117021358502264843) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 1144046255204073512) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245291) (lf 1144046255204073558) (lf 131407546245291) (lf 131407546245291)) (node (lf 3457383) (lf 1044936278686892054) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1206973497100812292) (lf 131951865421936) (lf 8560226107782356140102) (lf 1206973497100812292)) (node (lf 132504104607917) (lf 1117012562409111576) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 1026926280371372086) (lf 66526426865737) (lf 66526426865737)) (node (lf 1666396739890462770) (lf 1103500669920936016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1677893651) (lf 12886007880) (lf 1677893651) (lf 1677893651)) (node (lf 1432213954964668462) (lf 10469687368) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123709622460577) (lf 1035944475413495892) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 792723703497883684) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 126450683002891) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 119859653066792) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805189808295) (lf 1117021358502264904) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326271) (lf 1044949471886901328) (lf 3326271) (lf 3326271))) (node (node (lf 819750800901554310) (lf 126454307012632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 123158188621920) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177901) (lf 9372063002007264231514) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 7969876233336327274528) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8560226086891635212320) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 11543052312) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540187664) (lf 136352328155256) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856929895) (lf 9371972933313251541088) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11611021453) (lf 11543830568) (lf 8560289168072744091736) (lf 11611021453)) (node (lf 1080961229026328720) (lf 1144037459110920216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769369) (lf 100061330079798) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023651) (lf 1103512765488545886) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 116561118584916) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575583) (lf 128653330301000) (lf 12953575583) (lf 12953575583)) (node (lf 123709555343520) (lf 119859653066838) (lf 123709555343520) (lf 123709555343520)) (node (lf 3383707) (lf 936838891574001700) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 131950724382806) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 139650862661672) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 981901273039814740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 1044957168468295774) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 882806693175001126) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 128654404042776) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1035944474071318612) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735759) (lf 9150666050922397696102) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695883) (lf 131950724382760) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 116558702215208) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 1035927976699150390) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8523800663) (lf 792714907404861460) (lf 8523800663) (lf 8523800663))) (node (node (lf 819742003734659206) (lf 136352327729163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389089) (lf 136349911810134) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 1117018064799334500) (lf 15772442787) (lf 15772442787)) (node (lf 3227927) (lf 792727002032767018) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745649808) (lf 1026943869403299936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14698537163) (lf 1117009263874179112) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738633) (lf 9371954912317672259668) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 7231862348601457147924) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 125353386082328) (lf 1044939579503476798) (lf 13221666949)) (node (lf 7449485359) (lf 12885606424) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109332) (lf 1053962171115716698) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913489) (lf 134704134160464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715085) (lf 128654404042763) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 125355869569124) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658223678075989245982) (lf 8634103147273783115830) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 206716307046488) (lf 101165137199126) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120407194837147) (lf 131950455947336) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 1117021360918298730) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 119852807929928) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260711) (lf 114361558433872) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 1053968763756265483) (lf 12013854883) (lf 12013854883)) (node (lf 15906414733) (lf 1117015860944044072) (lf 15906414733) (lf 15906414733)) (node (lf 136355549880548) (lf 1026943867054456918) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490145) (lf 8560226080294565445652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 10470088776) (lf 8781587032269226901566) (lf 1138699)) (node (lf 16040583343) (lf 1026937269984591896) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 1117019162968784998) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367919587536) (lf 1103509463061299236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 1026920777309929483) (lf 10134659219) (lf 10134659219)) (node (lf 12819194011) (lf 116561118724180) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018337) (lf 123158187999304) (lf 53332690018337) (lf 53332690018337)) (node (lf 1720444884563509310) (lf 747685508200841248) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 1053958868151468043) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 136350985551912) (lf 14295801989) (lf 14295801989)) (node (lf 135805726957799) (lf 1144037459110920264) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473717) (lf 936857583271673926) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642884) (lf 1117024657037197323) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 981884785868357686) (lf 14027448523) (lf 14027448523)) (node (lf 1071986469458690250) (lf 8855446081551400173658) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3506539) (lf 8781587010278994346006) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8560081973902582349860) (lf 1335429)) (node (lf 10920940892388331929636) (lf 123151745089560) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16175079633) (lf 119858310889544) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324303) (lf 9150639026026098540640) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11611119757) (lf 12886007848) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 1117018059967332376) (lf 1466419) (lf 1466419)) (node (lf 15034163412) (lf 1116992771199664182) (lf 15034163412) (lf 15034163412)) (node (lf 1859763) (lf 101164466110476) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 123158188318816) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 116558702231636) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778806339) (lf 136352327729238) (lf 6778806339) (lf 6778806339)) (node (lf 3260685) (lf 1071946880395362340) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836638023696) (lf 1026940568519524363) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 57729796874311) (lf 123151745351720) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 1080980466318360660) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375433) (lf 8191093036038052151308) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630618117) (lf 126452897726475) (lf 972878685722574886) (lf 4630618117)) (node (lf 97318390243469) (lf 105565330522136) (lf 97318390243469) (lf 97318390243469)) (node (lf 981901281160872082) (lf 1144030865128407124) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 131407411994799) (lf 9372063010803357253738) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 100067101958198) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 125354795368488) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 1144014369366655030) (lf 122060489244826) (lf 122060489244826)) (node (lf 7986667575) (lf 891794099207192596) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 5771952135) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624272048) (lf 1117012564825276506) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603338648727339076) (lf 1117021363334217834) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490073) (lf 101166882029616) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 1080987064931844192) (lf 1335331) (lf 1335331)) (node (lf 15772377291) (lf 125351037157416) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642281) (lf 8855473099850629562452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490135) (lf 8560027921910960783380) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 131950455947288) (lf 1044943977549987910) (lf 188423)) (node (lf 4228243495) (lf 136352327729176) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1026943871886327904) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792662138928) (lf 1103466580496564236) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879456905) (lf 136350985707640) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 136350985846904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 8634112154473037873206) (lf 140202833862863) (lf 140202833862863)) (node (lf 136904835801273) (lf 936831194992607254) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111123) (lf 136348770959432) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 1144050655263965304) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 128649974693960) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457321) (lf 130854232850542) (lf 3457321) (lf 3457321))) (node (node (lf 8338730055520019054755) (lf 1080990363735162982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129755929673868) (lf 1144039658134208552) (lf 129755929673868) (lf 129755929673868)) (node (lf 58830516477995) (lf 1144037459110920278) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 7305631311597431685142) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 125354795368455) (lf 7969930296323065118788) (lf 614411)) (node (lf 1369121227842846736) (lf 119852807929880) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332287348761) (lf 1144042959756312682) (lf 53332287348761) (lf 53332287348761)) (node (lf 1085497268139327664) (lf 1103509463866605616) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 10403111059) (lf 10403111059)) (node (lf 12752076954) (lf 125357211746404) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315872) (lf 131954281152584) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 140203773386943) (lf 891800696276959264) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 1144030862041055243) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 954863182198259752) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 1117018059967332424) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 1071965572093034566) (lf 3408183) (lf 3408183))) (node (node (lf 30239724199971) (lf 11544002584) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 1080963977670688822) (lf 13893198023) (lf 13893198023)) (node (lf 1071985919098699946) (lf 9150621008329054142554) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3342703) (lf 828753601236353050) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 8560172045895129923620) (lf 1335431)) (node (lf 11745468587) (lf 136347495235608) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898670224) (lf 128654404042824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361574202983892762670) (lf 9372063005305799114848) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81605370723245044590002182) (lf 116557292929064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1117021358502264856) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 8486457137089800208438) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007269) (lf 972854494453497868) (lf 2007269) (lf 2007269))) (node (node (lf 30238247673875) (lf 125357211287563) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292319) (lf 1035944472997576788) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 1080983770222166106) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 882796795557085222) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 1053962166686400523) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 57730333745221) (lf 131948912115752) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 8634058127770183745620) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293515) (lf 6051207677487115059220) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 100064618266648) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 792728653582860428) (lf 1026920777309929496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 126455380754518) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452463) (lf 134701181370404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 116559775956999) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 136349911810088) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 9150566945342316298294) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783975) (lf 999880490264281108) (lf 17114783975) (lf 17114783975))) (node (node (lf 48930482233365) (lf 119855827861576) (lf 48930482233365) (lf 48930482233365)) (node (lf 4765294659) (lf 1053965468576858208) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 116554004594760) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293467) (lf 936845488643768368) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 1144037459110920203) (lf 3422871587) (lf 3422871587)) (node (lf 15906513099) (lf 136347495612456) (lf 15906513099) (lf 15906513099)) (node (lf 136904835916005) (lf 9150666041026793046100) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 882806691967041556) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 136348770959384) (lf 972891881070067792) (lf 1237127)) (node (lf 11879702695) (lf 123151745351704) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1117015864433901664) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107185) (lf 1103475377529241626) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027202705) (lf 100064618414134) (lf 14027202705) (lf 14027202705)) (node (lf 12886417590) (lf 954863187030343734) (lf 12886417590) (lf 12886417590)) (node (lf 1144037465621479630) (lf 8855491097756464660534) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 1121530463204868280) (lf 1071939183813967894) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86322065875085) (lf 1008922871206674439) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021443) (lf 116559775957032) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 1008926169741606984) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260715) (lf 1044939576282251326) (lf 3260715) (lf 3260715))) (node (node (lf 6778298373) (lf 1144040757645852683) (lf 6778298373) (lf 6778298373)) (node (lf 6376005711) (lf 1080992560946429992) (lf 6376005711) (lf 6376005711)) (node (lf 1630361895557480490) (lf 1117019159478976598) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359079) (lf 828753600967917590) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1663115) (lf 126454307315814) (lf 8560262135479863541828) (lf 1663115)) (node (lf 132503030849709) (lf 139646433148952) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 105565330669622) (lf 53332287332425) (lf 53332287332425)) (node (lf 811091) (lf 1103509464806129726) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672815) (lf 136352328024184) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179345) (lf 981901279884951636) (lf 123710025179345) (lf 123710025179345)) (node (lf 140203706269886) (lf 1044923083607834656) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805829787) (lf 125353386082390) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 1144014369366392872) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 1117019159478976584) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244351) (lf 1044946173352017994) (lf 3244351) (lf 3244351))) (node (node (lf 100617059360931) (lf 119857237147672) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714439) (lf 116561118855252) (lf 16040714439) (lf 16040714439)) (node (lf 15906726061) (lf 9371999951612480929882) (lf 15906726061) (lf 15906726061)) (node (lf 3457393) (lf 828753601639006240) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 8560226089090658467876) (lf 1597579)) (node (lf 15772016811) (lf 11543314456) (lf 15772016811) (lf 15772016811)) (node (lf 5704933395) (lf 116559775973460) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090799) (lf 9150639028225121796196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433745) (lf 125353654517800) (lf 1433745) (lf 1433745)) (node (lf 303125) (lf 11544002600) (lf 303125) (lf 303125)) (node (lf 1558297154224275530) (lf 9371900852629469298742) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8121147495) (lf 675621317093015572) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 128655746220043) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551833775) (lf 1144030864054665300) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 1117015865776078944) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 972868788104658982) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 1117012563684425818) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 981901273039798312) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 8412724220483030745172) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391829) (lf 7674566191972782178324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 9060401176) (lf 972878685991010346) (lf 10000375941)) (node (lf 1062946280693858444) (lf 1116992771199516696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 139649520484438) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762365821102) (lf 16443179144) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288604689) (lf 123156845821959) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 116559776546900) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 8634085132875273601078) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 738672811387944982) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 126452897726536) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 1144039660147687524) (lf 6644359235) (lf 6644359235)) (node (lf 128108474179749) (lf 1053958868151468104) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 104465953783870) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 1080989262411497483) (lf 11476967587) (lf 11476967587)) (node (lf 15906463885) (lf 1117012562409111592) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465828) (lf 1053962166686400598) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 100066028216374) (lf 1044953873154637912) (lf 79174032212100)) (node (lf 12819226795) (lf 136347495497752) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 1117018063457157220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 1103509462792863776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570207763) (lf 981884783385329718) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 1080963976596946998) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 9372026953419035902006) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 69826975096895) (lf 891797397742075930) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 87971467575436) (lf 1026937269984591883) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295802051) (lf 125355869110312) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 1144034160575987784) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 972885280779075652) (lf 3244337) (lf 3244337))) (node (node (lf 125355869642914) (lf 1117021359777448042) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 105565331488822) (lf 7449731147) (lf 7449731147)) (node (lf 130307900137643) (lf 1144050653250650198) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359083) (lf 8560172038198548529174) (lf 3359083) (lf 3359083)))) (node (node (node (lf 147335631970314) (lf 136349911933048) (lf 8191327255104513048646) (lf 147335631970314)) (node (lf 132503030833297) (lf 1144034160575987736) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972287513) (lf 1035933479626129462) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023669) (lf 1103509466014089296) (lf 2023669) (lf 2023669))) (node (node (lf 1677893637) (lf 12885491723) (lf 1677893637) (lf 1677893637)) (node (lf 1432213954964602910) (lf 119857237147720) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123709958062288) (lf 1053958873923010644) (lf 123709958062288) (lf 123709958062288)) (node (lf 3318163) (lf 101166076723236) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 126453166162006) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 123158187999272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 1144042956669141064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 1071971069651173456) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 128653330300952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434569) (lf 125357211877476) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941733) (lf 8486529217773582450784) (lf 1941733) (lf 1941733)) (node (lf 3391859) (lf 8191237162221244547104) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p32246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2097c057025d024603880908257015c095412980ae04a22a1c6970a85152e34b854a8a8f1a5c2a345498d2e1522225c6990895111634c844488931a6422446d38d2a1b4a36ac6950da9424e039909282a301cc0a8438180b60e021c1c05b0705442e359910aa18f0d2486351df807a42e2845c059211545360bc8057229947762928026a3b70f1436d41e183c247662ff86da8ebb031c038909f01211d4e3ae87529033180c1e4430190320c028ebc17d09f206a21c2c05b070947560be84e08dbf1b7c36251d38bee08ea8e8c61b0ded1dee3df877aa39f12ec61851cd8e121cc640a8730a36f036c09881208e3701cc0c191ca812f0754852405f8e36025a01bc03700aa017a01dc03b217142c601d90b080f7001c8db807aa397035c8e4c3eb0169471e00391b7a36e1c32324c0cf00c701540314065807a0192203c649080d471602c85710705470e3ff87d8a28f09248a34793902e1e4a8e0c07504aa02d28dfc27f01691d8604b876102450ece03b83b2a37b2f4c5eb860d17b905be0b7806b01c20aa409251bb81420a2a8dcc41301691c7e38f8096a36f201c37e51b58dc20c028d8c443092d1c5638a809683cf079c0f94819a362025a3ffc8190ffe19f28d9c665051546c638d87798fd61de28a8c007012e454437d47598f7e1d628d7c32505c146b602b818702511cde0b7806b0e6d1e164038784a35706fc11d51a98cb642b23c6c77f0f19469e192865b05151cde17d81410ef61efc39b515da2ba025a8d2c0410456468e0df81dc8e2f1c5c04b51a184b6199a8cfc0c90505467615c8332a2e701148b9519b8d7e0b72093c057030a049a8ccc421096e12828cbc4b71c0d465620e8434842b01b410a5193a312083c3a78810a32309f40ee49ff93fe040458c518f84ae07f23a7c7f90e9d463620e84812265462e87284eea3131a7436151878b6e16028c2c81f0f6b20643da518389de4394362480d901e203238ec71d012d46063d787c910491e7e40c879ea2ff068c199517d881e19aa8bdc6a709761b9a8bcc58f2149451606391449037207440d912ea2ef002c86c517587da02d28adc0c522b545ce0de81dca2e300ec86c516f80aa03440314745900e1d128b6c60916c9018602a803900c1049602780970ec204928b5c34307a145a601c90b88e17205c3855167a12e1f2a8a5c67d22961f2a8b2c743102e1d4a8b1c1a30669455e0289156a2c305948afc09700fa457638a88150e11456e0388037012131963048c648e331c6404b4789900e1e228acc3f109c1455e0da81f28ebb205c3ae515580ee454e1f380b48e531ca404b4727900e1c9a50cca150c1228623b0c727100e1c62394c71b0e52048237fc6ff0ec14516038815922891cd63f587348e831d041374733902e1cca8a8c8170e2d453e04e8282a29b039c093514b903a1ff2862c07721891d2637f8748a293207c3f0c8190fc1079e3a480970dfe1c720efc1df001e079a8a3c1b503e11d6e13780970eb6205438a5145807e02428a1c443021d1fde02c8263037a07fa380c7010fed450634e86e521334264360513f802200940ee513d807a017202fc0c500bd44ee1fa84e0a2731224516509d8d3a4272874c6210de51dce24184030b5a43a2382c7050ee544de0e381c90d2544d608f8ed0a26710dc381c7a50d8a1c0c40947078e0e206a898c08507a144be34e86e6a25b202c3b2c8190ec91c1e38388090d8944ae355837508b944a635a869505aa1b52885c6952215449e34e86c4a24b432401351238f4210da890c04103c1447e35486e68edb20743b6511d8f3e20643e1511b883a10da88cc11f055d2006400867ca22f104c33547a1901e1e8288ac6b10de5444e26791008e5f1c0c397511188e63b42887c79d0f6720743d9510d8f662074404510b8b721b42884c1a30a0d441e3ce87a9903a1ea2882c2ed05de0a641115103866644061408279016943fe32986daa1fb02140d0815ea1f707341308222a1f3067c042815ea1ef1abc23790f5823e117a879c6810db543c612e8222a1df17fc1b283c8a1db17d41d783c8a1d71b8c326881b103a1fc2874c6c121cf13b4872c80d101e1f12871c5af16a94386232841b0869437e0e081bf05e1437617682f100ea06fc12f8222a1b70c2417650d980aa018286bc0eb0211435603b83ef06920eca869d0d31ef20e3c7b450d3a19a3df41c88f66a1a3042401081e28e831d0440a875aa19f028405881a8a19b0e641c68f6c86fb016c1be47298fd61ca22b1c5630ada1a4a865c0a7015a009a864c1c103861a4a863c05b07de0df2862c3f10765430e35884d6a183199c337825b217f0fe405a50bd81da10ba85dc17d09b113c625c84f0a173033485746d78d2a1b5a85bc6950d621b5285ac4fb07d6105a859c5c70b821acc36a50b180aa033c02f50af80aa017a856c0d306560a2a26dc6b10d6e16f21bfc05b06820dfa26bc4db0162135a02ec05501a20172855c3e906f942a635184870d89429e34186daa14b1b0c29890a390161f3640c87cca1431a0c84fc6030db54276361909b8dca42664049097903a206a84ac6a108ea1b12849c0f702a1372e2338dcaa12316cc24186c6a11f1a8c362508d884e10a4013508b838a09741025089896e108424f4d099a1211b42388ce69a13338c2418d089a1f343c68f846b19e1) (ReplayFast.packedGroup 6 0x20be417806700d601a448d887511864a440a58e59095e393c18383050992020c05a52a584360bc2930c22d1356498c4eb869d00de01b493089c70c1217543f187e50fc2203441187f30dc612d495285a11372180446152a58c9a1b041fd846109fd44ce07d926313ae1a7420c842512c625f42339132a547271c2eac6090ba94a6628c85e6a5230bd40a582ed10971a1436d44a383460cc2116c4a312c611e407d929101f608b4251896308f2212c891899300de01b427684b52532202c3cf87e1086e19dc2eb89c725370ebc2565299a4c6275c2518963249f11e4893484ba4c6275c20c843712fa1e7c25d8646894708b493189d709461094940899312fa1ed425c846d0c8f1f0c27644a390ea08b493189d70d3a212c24386c510261f1c27684b509724a4c4c9422d845a121c425422da536258c07d926313ae1a74417806700d601bc32386c11016202440987650f6a1f8484b87c72502493c25186e709de264c17a818d10ea0414083814b02be12cc17782ed051e1a3c14c82a1004e07441d883431186271c116925f0a9226e2927d29b12c61ed4940926313ae12d425c8993249e12ba323d26313ae4a64323529f8a3a009a323c58b07f6498c4eb869d0d8a202c40487e1212e1b8c3028647139a4914333529d8972128a940c06b00de10642129280a5370fec07d806f00da11e4891899325361f0c3cf87e1086e10ec33b835525394a6e07d84792246264c94d929f10e94a8640986c4a24701ac0379241083a448c3db529da1da4a7294fc4e9031a11e493189d70d3a052c0af803f0d8a03ec93189d70d3a20bc033806f00da202c404879f0fc2425c21b86e7083219dc17a84b305da03ac14c802707624a762eb89c6a53711e4277926313ae4a6625d897ca52f202c36252958d2e4762949c14b095d4a463e187c50f3e203421b86730d894a3e0838448a51b147428d8026a51711e421b843501f60d54944c16307a206341fd84f4a50f1094256528580de01b42ea51bf84ee46fa941c67f0db54a062528992a4ff18a431380b524f61054281527d8c5202d293dc1a1033602d293cc80d211d49de2f986daa4eb1a0c40745db8c7a176c36d5273932649044b1527184fa0cca937c21b0bd1498e92e806b00de498c4e386db0d321a1434b89631372497c43a891b0fce436c3dd814b2482264a931d25d24c61b6c34288c324db086c175526b84fa19aa934c9cd0bfa230a933c1bf044549962fa85ff138e497c4dc52638612246a930c5f71185497e037806d2485497630188c2a4b71b0492cc80d0fc5495e0c68332a4ab1bb41765253a332494692587b6a49f052c43a524d831a0cc2925c80d0d89492618486f2a48f0fac20a80b4a48b01bc03685f90be226e44e392438a1a175a920c41d094948fe03880c7016948f600681dca4770d041be51c3a386157a8b5d16b076548e602281e2a39305f406a91c8a46f1a5c0f152358a3e179a919c71d24631dec17d522f84b20c948d9522d84b619741f6863ca45701cc26784cb016a00540a852298c060f3a913c4a9212501960678064a44b0d048f05223817a4886017807ca3cf17cc8f351dd8a4e477290fc65d0515487632b8288a4371a6436d434d869a0d2c34952198c4e1bc290bc25901a60ca414152158e8a07c28d9c0d72365484e1a090aaa42317d42f6520f801a42ba906c5190a85482e2f892098c3617aa903c25b0cb60a1a902c6630db5480e191920185260bc28ffc28b23fb17f411e51fb860e02d28fcc2590312472a8fbc5fb0db547d60c490bea3e7190431f91f18a3e17b28f7c61d016947b60c8807d0e771c2c39d51eb868e0db28dbc3f9236d42fe13390bea3d30fd41c151e78a3217b2391c7230e19479628f8584a3c717c42f651e187ea0df28dbc6ef103945861b685ff0799457e32f86daa1a714f436d50d18bfe0f22687c3c70db5342634a86da903b099c32048178e72064a11ac2350db5205628590a4901f17d436d48078dde099c191480581c20594384873102810d1e1a383450d251d7601c90ae85a31f1c2764159807e05643ae42c985921a2c16847578eae1de417d480380d2457a0f3c05103cd200605c916082df093c0b747f98b16434a3f7c04521a11fb66848d0e8fd7059c8db47db808a07720a0c06b028107c602881f0828701ac0a1437980a60de21d1c06f07450dee029837a83eb01440fa41f380a207ca091c04f024504860278120874301bc1d0407d80d201f203fc06900fd1f3e40788008f93203c3ed47ad901e1eb23b8c80f0ee11d36407874c8e5b203c3964781901e1f3a003c807000d1c8e40387228e2b205438a46f9902a1be23b5c7810ed51d463c087508f8f1f243e347bb8f921eea3d7c7c90f5d1e963e487a48fcb1fe43f247dd8ff21f723c8c7f90f211f463fc87d08dfb207437e47df903a1f7a3ebc81d0fad1dfe3bf87ee8f831dfc3e0479b8efe1e6a3c3c77f0f0d1efe3df87ec8e7f1fac39f46fb902e1bea3c1c8170f0519f6402867c8ffb200c33e46fd8ffa19f2003c6fd000d1bee37d80068df31be4003514780a2451a8e2c3e92389463e02c918ea1f701d487d50f180ea43c2855c05b215542d606a90b48a8b1a5c2a241fd80b207f2102c0590409080602c820083ff01640ff420380b2080a111c07504451b4634a86d0888f1a64223412d80ae)) (q (ReplayFast.packedGroup 6 0x22364198899023e22329c3d38700aa3d1c35886d30d2a457a9c6ceff040e3cba9c5c8932713235c0f6893ea70f02b404d8055082e3d1a9c2c05b00b24e0e28b8584a703016c02a8f428c8f1ffc323537f80124df600b81e2a65302b404d9328a6f71a54055809b26ee427c14353778cba19949bb5379820249129bbd1150d620c9436941e78486079a9bac29305d94dce0bf8128a6e300f486c536f87ee0e129b6c62d0a3e15fa3cbc6b90de5184689b81fc87470e8c30887bf0f2d4dae24e8142a36b05d412991b4a6d3013c0b9871ca6cf0c9c1755365818e05540484f538dba1bbc17f8f52a6c706942088502930f1a84351869b1956261c6e084cb06321bd24c3c6a10d4632ac18c8986a6c310449aed27b0a05261e350869b0d461a7c6ea8cab0dea1bcc26884cf0c6e18ac1498499130e260c9ae82eaa6bf1f943dc535d816a10449ae8223010e180c8b583cca6bb00840fc935b82520b4a9acc9fb02022c527d4c10110d13e5e7d48fad08a23e5a9abc05903fe007405a53558c424d4e35b86f0a6a31a7c360534f8d6a170436847a786b210ec3d187a70fa21dac29a867905414d361ac934b8a1a14ba896c6b9061e1bd233ac5a10cea1f4429886710cf21b0c89682a08ceb1d9c40882a10cea1b0a9a4c17b257d4a0625c92810cee19cc2e891490dc54a0625c928126794d1e0ea82a10ece1da43e887a50a6219dc21b53458d3a1b029a1c4770b464d061ac897ca67f0ebc1e749418c1214344a085d0a67b12e424f533b8a1a1f2c3ef85d0a673181c28985d0a66f180c047823aa3e301dc03a91f0a66b0cbc999c2690c9d458603b8071003e002c8b083caa1d31adc874533181f610da997c07700e612c2996c6b30da54cae08f8fdaa653196420b5327803a07f2331c663050d4c6e03b807523ce01c400f800b0bea4c6a904c5f124114c9633e93238f4a10d2990c10f02c14c7e2f685ef0be2190298ec6050dc94c562fd9314a6370db41e7531980e2002c03a801d03c608f298bc5a921494be6038807504fa4be2986c07100e64c3230ac6150f7e1c7298ac07700e2103c1e653138a1a14c2988c07700e6132c258530f8b5e1b0a986c1a302bd4c2e2d28530a61311ec88d530180ee01cc98053078d5e4462982c41b08d210da981c07100e6057a980c42509654bfe25a84a0a5fb158434952fb80e2002c03a801d0db648dc11e52f98bfa08ea904c07700ea482297bc4b909414536038807302be45340b052f58f9e2082979c0a501320a1a978c61b0cd54bbe12e81c503fd4b9e12b92e68397072c0e68692a5db1a4c0e682f0a5d7422423684b70f6a1f0c27752e980da090438e52e7837a07fa37cc05103621be283ac0d306560a0a7ffc4e709d63dea7fecffd09ca13ac7ff4ffda0ea13a47fe52e58d4a1b92971c0d325c305ec05a52df87761b6a96ec0d325b705f405a52d987ee0e0a821c32b064e410a96bc5a70b4235d240dc81b10114b562d0853725a7428c36152d18a1a14d2967d2bf016a01cc17852cda4b2174a965c64f1d3b1c04408407b809e01bc2e68e9d1ede3c9475d80bb00560cec0da80db00f546168c284a0a5930b5c36a52c787ee1bc2962c045021d4b0e39a870f00f905060b680e102814b0612c8282a57f01d412f80b4a57b098c0fe4761809e1d8295dc049004d4ae60d98214a56f148495ac6bb0d254ace13d86030ea7021c11d426f848209bc3a98214a56317fc2a452af87c6153c1bc52ad82fe03bc097434987de0d22955c4ed0f861f143cf880d087610dc1c586730d814a8e2e9928985ea084c17552818f7620943dc87e50c121744146c6710dc50a16146809f050949ce181860f85260baa260c4c10c1e1b8a932c08f02c5498e9318334a49b0bd49265263a3f2141a92ec50b0a61491620d8463086d3e562af87d70f95044e20d81129caf118c25d917b1c9f13bc4ebc7c71049044e231917b086e1e84410410d8226003408649d38c121b924e6c25f0645271e21284449373122c25349ab8be21b6a1a4c3490709264e30086da92c71a5484f49418a5e230e3c087e290eb17dc36d422d845a274c34a925d0db520be25c84ee894f1094223422d845a202c727422da54626e43f0822d24be271a116c7e1045a49143da806b00de129c4d586db0d061a644179272894f1f8411692450f6a498c4eb806b00de4a744c988c30db601ac03688750436052c72b422da54626e44e685a10fc21ed43e6822d24c6275c34e86bf00d2129c4d5928912c64a04224844706aa118429786c10a1220449328701128216f4201864d0c0a179c1de83b51f294a2695189b90b421f84116926313ae1a7423c86c11026230c93287c712fa0d54944497d8f3e1f3429786770869129e95189b9139a16843f087b50f9a08b493189d700d601bc93292ab12c64a0422483550a5e25f42848677094e264c1d785ed0bce12b413084c90c81129e25f84a6a5574a8c4dc92ab06b22502955c97d08ce4aa620d879f08694a9e2128448a547393c40587e12522498c4eb806f00da17e42f992a313994a4634b86daa51321d40479288a4d3023c930c14b02c144ce1b284489c9f498c4eb869d1282393c3624e598fca175a727c47112f9246e1b28548845b246c116899301f61b6c34c8963224611f44a0422d845a246e9309268845b44cc11689ab0db6) (ReplayFast.packedGroup 6 0x4e049ec53e1864e06b29ecc88d0d3247642e3489b911a100c9c089e5071e0e3436388130f8e0e1c02a8f8327ba3d8c8d8889b1d714f0e4468496a6ef1adc9bb5381870e4e0402a8e4323ed4e3619d83a0a703006400488a506da272e34b91f68c2b016402a8f1f009a3e1448a82510c29239602c80551e3e015c76886b90dd61adc376891513963d52452c5fb2435226e9ec813109dd1c8e03e87230205223e02a806900de3a3c1de8f44911b02a404d805511362394446888f0d9e4f0c9f088a5035a4e041c38f41088623c49ec85b9271d4e063679380914b016c02a8f430156026c02c8055003200241c38f151e820db42dd88a50a7e0a2c9c653e18d9e0154054809b002a00240d6884311e24e041c391431e814e969d288e0a7bf0a4c16753c3911a23f29dec05b00aa3d0c1c78f4ca737016c02a8eb9071e3aba447c88d11fa02a444693c3113602b402d805900ae4e6c9de84df12124f7408f88d3111e16142c3868f0dde0b4a9eec05b00ae015476a838f1d954f4e02d80551dee0e3c777491980b601549e9488f80b60154447890912324f4e2cf83751ed94f0e44d883b0d2a23a436d53898d621b4a446c88d10764e2444688e50d9e226c1fd93d911d219bc13e8834a713223444d805b0012005c41d93d9271216e42dd8833271e211c0f181d520214f06285852ea77f09f419a48e98bf64f62446c8e500b2015c44686cf11d20c0c16453b780aa3d028a8c05b00aa3abc1c38eac91e301549db48e991ca2234367805900aa3c5444688e911ae4efc49848e991ca2234367889b00b601548a8840327824efc47885b911d20dd47a153bf823e4efa9e0c9830b724f029dfc8e50d9e4ec602b80551d8d4546470915112e54e9620188f0a2a3015c02a811f1d8d045e08d811722a12236490888c93970aa447449218d6a0b54369488d91ca226c02b805512424e248c8838f1daa223402b919100aa0e3c76a83871ec6016479186cd0032002400b89cb270a078c1b68f0d0886081c75c8f3d02620cac77b49cb80aa46441c780591e460fec9e18403139607b41ba88da9397015c02a8ed500b23c8c4e588e90bf60aa433783251ead4646366805b00b2015400480171e323db49d285b10b3e08241058f031e66078c8c8938513954e9602a805b00ae2234765539b80b6015449f8f6aa713226c02a86d3277a4e9449fc38f1f0d248646b805700aa4e6c02c8ec100ae01540048017112607b449f86b3270a24ec0f1890f83aa3afa472c90f279a01547c093bf277a1b4447e805700aa3b44894888d2252016402a8f1f00ae3b4400480172712078c78482071e720c947aa82a903aa2392487c055279a226c34a809b00b2015c004801727b64efc9de93b10da2243c8948ed11e3e22349e981e31e12081c79c8325222a1b6c3019206921f015402d8f6912120dd448784031242442c48c53db80aa3e029ecc8430806213a452c5bb1126100c45253d79d8204d477353d38b6e16ec9c493c3080623c40f689caa7a30a449e853c980b6016402a93af871a3c629c4c5b727114dee1038f38922b016c02a8f850ab23da244dd37b275e245444d93cd10664ef402a8f790da2016402a8f1f0156002400b91b327923ce40f182071e11226e9d793bd122a226c9e680551ef24f24368489ba6f6245405580550012005c0f1889b279a4f4c7bc888f0412081c7c191b31e714f4e02a8f08a79f3b140998ea69137002400b81e327ae4f4c9e7846f113607544d353d780b2015478f537b922a016402a937b279a3c7a9e4c0ad01364f229eac05900ae0154760805900aa04cc75253d380b2015477c53d18a164974356914aa79f002400b81e300b2015444c897703aa3be29bdd37b279b4f349e78973090a24c29e7c46f08e624e29e6c843107611ac41f53cb88ee20ea9e1c8e103da26a29dec0ad01524ef29bdd3c305aa4ebc48a80ad0152026c02b80550012005c7688f7909be2234358937b0da23ce41038f0903c64f262dd8416a78f17d431e53c580b6015c02a8f811da611447b553c3922a4efc02b805b00b241748268fdb2062114436a86b30d6a4f064bd88db03da22629dfc0ad01521b549dec6b109bd4eee7a481351d8d245648a93b1275d4ede9db8ea900ae01549dcc1311d8d4ede02a8eeaa76b3b3c0988eb2a7670054004810ea76302b405484dea75f015434a93971ef54eb6056809b0bf6105a9d5c09b015a4ea68af8416a74f04044a953a580b64132168c6e705a220929d1c2071e794e4e17a9392a723002400b85ff270f180c0f2537780b601643108586922b4e1c367891505aa4e449bb805700aa223476753a1a70a0db29bbd3870d9e24549c8889305aa02b404d841726ee17ec33486211142016c02b8055113222341ba8ecaa73f1e7c21d5391a70e1b3c48a86b1272202b404d8417273b17ec684539b823e24c29c8c05b00b2015400480172722078c0ee93851ece3df478e8553041624fc79b85b104fa272a48ac6b10d2a2454447539990924e144235397815a026c9cb4915815a026c47e8915272f47dc20b491580b6016402a8f671efa3c742a985ab12324e1448a521f8156026c90f4fa986120cca418cfa910614e5602c805706324e4e14982d2a323002400b919105ad4e4602a93911e0e016402a82091e394e4602a8f7ca71f212441d8375107d))) (q (q (ReplayFast.packedGroup 6 0x38c47a40e58d421b0440487a908ba1084420811f01c6237a049c00300aa016c7a18f6d0d9e3dac02c8f1900ae3b2c05680a901260a8c1548f5109c20c2416d40938126236c071c6b92729024e05680a909c1000e02a805b1e863db436781b91ed613e477780c100ae3b2c0b380591e3201342658959012626244c5869d2312202c40490970dce1b8c12782a907b2049438c800301c603943a287ff0aaa07d2049c46100aa016c02b8ecb00b23c640028f4303723dac27c8eef02ce03047b686cf0996108c08f809311ea0b8402a805b1c8a005400481090db6045c181917e8127015402d80571d96118402c8f191e8606e47b584f91dde059c0608f6d0d9e132c21186a10d82202484b805500b6016478c8f430126093c1218f51235e3cca049c05500b6015c7658f6b12b206e426580c102ce024c02683010dce269c38a88168603015402d80571d96047c7b589590372132c06081670126013448a8301134f016c02a8f6d1c8a0f641ff8f6f21fe27a248ac05500b63dac4ac80c10dc60f6448a495980b60154037806b1eca12ac76f491580aa016c02b8ecb02ce013438a873900aa016c02b8ecb02ce064a211c04d104e214c41f88590d42462440490970f521b9c371845d049e0aa41ec84230e51225e1db86da8e5b006400485ff06d9161e22193b28ab717fc2e345578032002494a836c837327940dc433f9e9a0e2c7a041b9812622344d88055067e155c4d4859b03723e0a2abc88d136202b4054809b00b601544b993c508e2137c7c19377082e1fe219fc33f0aae024c44689b1000a02b4054805700aa162c0dc8f811da23d4c220855b135225cc26f845508b62394360858b0d32016c02c880b0f9a13cc2c486930c560a3c4d687ff0a1a0d944d3455b86ea25ca19fc557012622344d880ad0136016402a895908fa3c7c19f8f5f070e0e2c1ac8f791f06269c2c38416867f024c44689b112b211f402a8f810aae016c00c800906aa0db42ad87f9067e1b1a2adc05900aa3c7c056809b082e156c2c3d3290b6a24544d4455b80b2015478f8f830b0e154c4d44557812622344d8805b00aa155c4ac847d27863da22abc9e50aae02b4054805b037241fc9ec84448aaf024c002805b00aa155c22181b91ed1155e44689b100b601544ac847d23623da20dcc093111a06e2299c05b00b240e49e49036800b001402d80551d5d0cfe9cf880a8373210c24489b0800b015475b8093000a22349e684951d69001602a80591d4a015c74f8ea9009a225c750816712d63ad427b8eb322a24e6c1ea838f070e0304367800506ea115422d81b9067e0cf4034806f1d160ef4758433f80aa016475280ab0136094412782431d763aac8d38ea6867b059c02f871d0e7e1d2419e41b980aa3ad475486cf00b23a940d881b9036e3a8c3e588090a7e14cc36089c0867b059c0fa811f032906de0dc81b70df9001602a80591d4a015c74f804d105a2624153833d049e0aa438c81250f12001407180e506f6156c2ab89d0867b01543968eba854f156412887190f120dec002833f067a049415582a713a31b0437e880892d704d4450c451107d225e27c84fb0e9f3ad41c68eb28e5b3aac84e86ef131513ce1aa85090a7214bc4d3409380aa138c9c080931d664eb402a8e330db5024e271938100b601540498f6707c739149cb4093911a4f8c049413d8ece1d3c108409381264e04446813d07c61cb42ac84f287c7181402d80590b16153c2c189d10b66228209ec88d015a026c02a8009002e0f8c20b8e471e0e3de48d88f5d071604f47be43e3911a015444b896b2362125c1f18f7d21a70e2c7ae496b80aa3de47249396912f015444b8f7926523e1244bc88d00aa125c34c915f21fe3dfa396c0ad0136016402a8e391e3a4ea479144f3911a4e0404980ad0136015439684f3082e12547bc472d8c0a22349c0805b00b2160c95544f380aa002400b896b1c8e3c1c09ed0d303c5024e9c0888d01264f8c27987c5101a1cb409e88332122214a049c89701254fb628b85448127024c9d6888d27da486c24b53ed80aa1b6c72683911c914e8e9d18f22912f02b404d8093082e22349f7889692d74fb49d94897815a026c04984170cca4e0444683e3112e120c23b896a912f016402a8f1f1e72081c44b4f53815a02a402a8445084a13647c083891ec10f8e9d6921a81274e04446805501264f8c7bc409380aa4e047bd8e47111a11848d88f5d066e00d41c58f7d07c6024c79b8829822e1b6a3a3c5c70b8a145c2a441178156026c33085c70c020a1a049c05700aa3b3c0b380591e3a06c410380bf0126045a1f1c05500d201ac74a8ee102ae20a208bc243009a1c5c38e81e70df61d242ad855701c603940f886fd022e202436088528127016402a8f1d0486015c7678167015a02a4026809307c60dcc1ed8f7f03e63dc43a187470df61de40708ee109563d4c26e480180d620029f7c49727db1a648af52398a7e48e2955d2ab13a1161e05680a926ee137a2c1c5870d0e160a9f5c0a927d3026c0d652aba1ce1b1a7f6c1671fd9225e45492ab112d4dfe29f937ea7cf1a7437153e5875e179a9c0c88d27024f8e241848510a54e0602d889b00aa3da44f2c88d092925a6301808f07a1226e201888d071a0e3c1c3938113ca1b1c405879f113625a48708982a7b3109426c489b9136) (ReplayFast.packedGroup 6 0x3b2c75784fd0db605cc7b3815907ae0e547498f6d005e02f438f8f330486200a1bdce3300ae01541bd8ec91dda115c27e86db21a6455c0728f6286f701541bd84fd07163bdc3678e3307c31b6c25a855a86f70e2c19b838707c238cc27180ad015601540269151234e3bc47be817308ae1b6c0ac8e950e3e3cdc32c878d0f820dec262854d0ab21b747bf86530c811c7e33090ac8cb301a412180bb0e3d0f7615385870372016c02a8f431e823bac1c384fd1e8d0a9e81c84e30b0e000c02d805502d60a9c71f8f431e820cfc1c383371e8e0f7432c91db1d1d196638980b924410f7602a805b1e86015c763845707c202b4055878d0f820dec262854d0ab21b7432c8f4e854f40e42c380031c660a9c02d80551eb246bc749802f017205ac0c684b507ba140a8d7c18d096a260e8ed85028cab476c74943dd8db602ac02d8055009a005c30185f5076e088c7b28f2907ba092440142a78372161c001818d207212d402d8059235e140c8d8848b054e197c2c5855308ae25ec4c485830b5a19544c142a7800646bc25a818d0a060f140b5805700aa476476a8e9b01720a9a8ecc1b92362122c00184b5031a156c8d751b1800612d40c681b90b0e46bc02b805527663ab474f838b08ae3ae48ab855aa287090c8a151af9c661b6a8d3c05700aa3b241c38ecea1a70e3c869515180aa45447594e3380aa00540048699021e38ca2adc55b0a050a9e03481b90b0e000c22b915707c240e42308055009a39347b183871efa1b6c4c482a71f1219544c186c71d3a19328abc0550d2a1b3c2458f6312a60d648ec8976a287092479346598cb2190232fc05700aa38d4764838707163b3c76a86cf0cbd40e62c381b900b6016402a8f191e2a3c5c1c3838b1e3a3c8c367805500b238e432fc6db0ab7197c2ad503789fa4eb27ffc6cf09293dd62c5859b0b5a169c424884f108e17e475dc5170a853ac63c8885312e72044363474f88ae20fa2c3c1b9002a00248a1858700aa25641808eb28b0f4a542c3874f071e015475c81b90d9e000c02b8e9f08ae25cc4ac91f71305161e02d80550b0e3aba4b9c6450b8d07c60d881f08127196c04945878b0e06e23a7c1b900aa155c2218ea88e933d0c1c48f408aab1a8436241b9800612d402c805700aa005c0dc874f1d5615544b983e106e63ac479c8f791da23c7c0618243070e115c7af882d24724da478487490362081c0f882a91eaa13fc054809b27c23aea758c4b509fe4f324b9c05b00aa12d402b8f671ed23b2c272844f09fe25ca3a7c00300b6015c02a874f1ed23b4422b8eb11d6f015472486da8e9f1d3c001488787220e5c7ac474f80b6015c02a874f1c8a3b2c2278eb68e9f11344f488871d6d06e602d8055037215547578e331d6a0e241808eac8aab016c02a874f1d5d06e602d805503723aac7a18f491c7e0e241808f40837306e4001437380b601543fc8373071a3df2299c457130616b44c441b98aaa12d436d81b90a024eb429993cd1d77015c02a8ef31ef23b44274845712e514ce9d684b500b6015c02a8eef1ed23ffc765844f12e50dce02d80550ff23e0a0dcc6db015602a404d832b035a13fc9028603051100d612492b8800b09248ab4003800606e4002805b00aa00d43fc8eab06e63da42998f671eda0e4c7ac805500b6005c91c8f0300ae3b2c7228f670156013428386db0bf642b479992df078e180c06182431eca3a4c1e9802d117722ec40143739d56016c02a87f90156016402b804d002e3aec7248ed11e3e3de47c183871ebe48e478481b10a0e1b6c2fd90ad1e720f1c30180c30486081c74b802d06e622ee41a811d11753aee02a8057071a3b3c2288eba9ea7206c8c44ebb80aa391c75bc6db1d63180c45d4eab80b601547a18f49071a3d1a74ccf6d07123d8a211c5fd0db500d60dc8003084627a444380349d23090c0d88373900601f41b9870d0e8a07ca443c05b00aa392472283891c8500d6725840f09f602ac04d805b00ae01540268017110e3da47688ef31e123d7c0b380350db60edc30185f5078a3dcc14382231d2e0f6c79c89ad0172200a443ce4b081e13ec74886db00aa016c78180591e3202ac04d8603050e3ccc10388869d2302ac04d805900ae01541c483911e2e3b247768f011ec606c40b386db076e17fc30183c51eb617041438e9100de0f6c2a68f3101723a2e10381e69c97002400b9391246e1b6a4f4c3c113cb256436d49c18d621b424d6c05900aa090c1208f10934f18ac37949598032002434c869706d9108e02a805b1ed63e041c48f61071a3dec725830187821b6a001c1b9000a016c02a800309ee13f47a58f6b1dea108c7c3838b0601108e02a8e4b0d9e108c4148f3a8847015c02a8ed302ce392c05f85871ec21b6c02a80591e42090c02d8f6b009a0edc1e28f751d320f6c01788028603161c7b040938156026c1454003800a000c0498423070e0c0248ac72d0db50c0602a83010b0e3d02180c055122a25641808f6292b3110c3964555802a00242aa4915802a002490d810e8aab1a64087442380aa391c36d800300aa00147a380931efa0c0636780e58bfe039208bc14b26e903962fd85c6812701541c7838b0b0e3d72001c00500b601547b38003072a161c7ac40038126000c02a805b1e863db43678f6b00ae3b2c23080ad015213840728853023e)) (q (ReplayFast.packedGroup 6 0x199411382868127016402a8f1f0486093c1288f391eaa3e14192921f01260dca0b8c11d032201ec001805503de0dcc7bc838707aa3d7c19f82ab07360e740b882bd1ea90e7606d8055009a1ca4034806f1d2e0ef47b9439b80aa392405580c31e721c7c36d42bd83220e6c15e939500aa01ec0f78f79070e3d7c00180fb015a02a40b993db1d6e1cb425384e087370aac08e8836855702a415181910006036c08e805503de3de403d83d5055602ac02c8f1f05523d54191839b070e3d7c27f88e5100e03ec02d938f1d6e1624396868d088d0e6e05480550006064406d811d00f607bc7bc83d505564fa219fc05900aa3c7c055824304a23ce48d48f848557016402a8f1f009a0cac1938f391eaa090c06182a902e2209c39441ef823a0154724807b272e015427d874f1f01047602a8e4900f6000c07d80a9013604c4779811d1ebe0e1c7bc81ef035a13ec2258f8108ae4e9a0f7c0fb272e112c1cd411d80aa000c0988ef31c92016478f819101f602a404d81ef1ef204740d683271eaa0aa436d805900ae1cb42fd8447274a1a2434882d2823b000c07d805502623bcc0f78e49015a02a400a811d034613fc36d872d094e111c27081510d22436a08ec07b00aa000c0c881311de607bc7bc83d506e6016478f80ab009a3adc38f8f390486030c1e389091d2e04741f141ef80aa39241804191800601540c881ef276204cc7a441ef80aa015c76381ef00aa38fc00180fb032223c403d93b7067e0e1c7a384fd275507be02c80551e2a38fc1808f47073a3bfc0d881ef0006223c06d807b00aa013415583c707763a3c7a280bd00fa0cec8e3439d80124ef429f8017270e0aae02a8e3f0db507be02a80031c7e00ac0198e8f1a1e3d020c8c05500ae3b1c03d874f032107ae15488da8323064402a807b03de3d1c1c38f41277a0e3c755846100b23c5402d80571e9613e444d888d136207ac47082c905ea3d4c4da86ef0dda3d3c16785590d1e16244d441eb911a26c402a8f4b00ae3b1c02c8f1500b60aa41558f3f1ea61b044da880b0dde1bb43e68f4f0ab226a42798588832301540f78f4700f60f5400180571d8e0134775882702ce03040dc81910e4e1fac0f5805f0e7e06520f5c05500b23c540f588328323015402b8ec702ce1cf40c841ef80aa38fc1ce9396824300ac03480db02ce05bc05c870d0e121c9c003871503de04821cec39d00f6015427e84fb1e923d2c226883e873b015402b8ec700f63bac4b5883f1e92115c27b8f4a8737068c41841f5a06e1b6a0dcc4e303e90496350845d0f5e4a8203dc05b00aa000c02b8e451e863b2c06d807b024a3bbc098816702461c9c39e81b907363d9c1ce80b90ca90e76271805500b6015c7658167026206421cdc4e300aa016c02b8ecb02ce036c09881230e4e1cf4060819083eb13a49c041b580da06d437d416f817201f2092c05b00aa07d47b480571d96036c722839d024a4e5c7b34125a7d6015402d80571d960c9c7a8817100b23c641958f3304860aa41cd80c307fa04940b780691dbe055474943fd80aa016c72283fd07fe47dc4d7439d80b601540fa8f6909fa015c765839d01b60e6c0d182e08737016402d80551e32015c76580a90136475c0d381a91ed60cac19384fd02e63ccc7a88f670486030c15483d7105a04920fac05500b6015c7658133107d01ee001805500b6015c7658f4303720e6c7b381f51ed2433422783931ed63d64283805900b6015478c80571d96391407d80ad015602a400b86db0e3e1cb479984a7088e090c27090a10bea4b7c1e3845904463d940b88f291ea21bbc03d88c488b3015402d8f671c8a02ac02685070db61c7c79980c325be0f1c7b28e9307a60f8e015880283eb015402d839b1ece06e400180571d96036c7a18e4507c6047c098811d1dde13e47b5839d0db6180c1eb805900b6015478c80ab013611640fa8243049e09447999043243a3dba0fac55b00b2016c02a8f190156013400b805f0e321cd43bc874503ea3ca411185df0bba3d947b7936b236a3b7c1738f508ab702ac02d8055002e01b40378f291eca177c11144598156026c02d805501863ccc2fd832b051107d60da8249228e07d42a689190b8a17e42e1439d80aa016c72286cf09160e721f1c05500b6391436d860310690e7648a83dc873706e402a805b00ae3b2c00180fb07c63bbc098839d0ab613dc7b5845900aa016c27b8f6b08c23db41fd8f430736214c366840f109e165c2d193988737016c02a8f6d00b23dd42cd85ad06aa2124427839b0b064ddc3c787910c0a216484b88110dbe1b922adc05500b63da4238846510a620f43688689088d0e76001805500b6015c76581b907c63bbc09880db01f60e747b48465107a112c1e18e93005602e4391439d8b16000c02a805b00ae3b2c09883fb1e8611843678eb107390f8e02a805b00ae3b2c27d84fd1ed6113c7b441b980aa016c0018f4300aa016c02b8ecb0152026c9e68f69092a223436781b91ece0f8c77781ad05aa46421f1c13109d2210a0dcc05b00aa0f8a001c003037238cc9cb41b98b0e016c02a81b9098b3d0c7a083871e8d06e62c381b907bb016c02a837b854e3d647b383951ed90a9e8698f63070e3df20dcc1b900063ffa0acc3871e39000e2c381b9000602ac02d805700aa013481c82a707ba38cc1bd8f591dde) (q (ReplayFast.packedGroup 6 0x5aa155c1830555024e064809282df00ac0b7473584b646a2397c0ef26e51cb62c6925c8e5306244034727809e1faa391c5f325311c860c192268e3f178c87d4719829612c238bc14b0e1b12bc37cc69105e11b7e1fc8261016919e634582ea8cbf09a419946598cb223042f988c68cb318042fb89bc8cab203436146538346140a31dc14b037118e62db86d30b0215fc13182b907ea48ec2a38615837a07f22c3c5ff0b0e180c46045878b0e180c2fd88ca8b0f180c2fa88c724be14343f187810a7e22222adc2930595155e08093048a7f075498545338d6e4922279c60508b70c3c3cb445984ae080a22ac021001a078a1ffc2b504010ff619581aa87c7496436243e18d1e16121eec5190be615121e1c6511d3a1b1a1cec3f304c2179431e439ba0aa41942e6904086e73b1c09a8eea83df168c0f7437186de35e43038d7e86df182c3048d72867b1aec28b857e86730ce42ca85af17250ce65cc85991aed0a9e7be90cd1f0507d60f78d6f0b5e2e420f7c5b10b5a2f320f3c58d0b4616846bb41e180aa031485f41b9884a12ba0dbc69d21321b8a0dac339074106562b4936e832307148784173819a018a0b5c3f1095613720acc5f50a4a0eb42f3413b953e048e0ea8ac6823718e4059863a8207086c11c40e58c161b9441087710f920ab433c855e81bf142c92e860b1f29024e11380438086024203dc46908de11d46d2407980c64364050801106f901369e58842806302b405585fb278d000e03d80790006015c02a8ed1071a0e2476789e91d91000e001805700aa01e40c8807b1c6a1b6c1e0865e800701e402b80551d9e4f7403d91a700064dfc75f400380ae01e402a8ecf032201ec8d3895927ba1b3c00188291d8a030c1c783d500b23b04230804d006206c41038833115220ac44c824306ea0dbc35081e703e61b043a1880910261bec3d4872f01be04ec0b5845e80f3000c03d8191012601e408181310246046c249869902b20f7407286da82b3046c02a83fb09fa13dc77a8eed07160f840b94123892a046e02a86950d9e0a9c1fd81f502e60e2c7764103812601ec08181950929040e03c8093032201ec02a810310a61b3c153883f09ee115c7b0838b1f0d040e271882700f2024c230807b000603ec02d805900aa1afc7ba883f271e124c22b845b08921b04344868d102220242c48701212e181437188590c42213c326864f07f60e1c0ac8f61023613e477640798126064403c81030d9e25641b291f70b8d040e049819100f21b3c249407980f2024c0c8807b0006048c08181b7036a25640b9805513ca17ec1e08ef1092a13e42998f7a836f256400c800906da06dc9c286cd092506de02c805502e606dc2a98f1d03ea3b9a0dbc10112c106d64ac848b111a115c1b2897702e616ac44c417380aa3df40fa8ef68207024c03d810302e6122c0ca41738322024c08186cd00f6006400481728247024c09184e3092a048c2718003026201ec0cac74f1119048e00181310126064403d80190012210c09186cd091605ce9d0938e8247000c09881038126214c24980790126118403d805b00b220fc1b2938f08ae116c42385830b4e1814360881110121c0484b86e310b24ddc326884e81b71c1c3714079800601e409881b90182059c03d838f12b2015408180db02e5046e09882430245040e01591ec81b7024c0c886cf01b60d9424940db800601e4098809303221b3c42981b9104e030403d838f07aa25641aa846101b60064004836d108e10c441f837506de116c22a86c1101620243e6811b036a00c40db81950df21c84081419580b201540ca41b782ce256402c8055036e343c74641b783623a2a0dac05900aa013477c8829036e3bf4121833c8237074429b407980f201ec1c789590126064402a811b02e7343c74d411b92b21b3c36d85fb0a76171a03cc07b07f6024c00180db032201e4015855706e2046c245837309f202f403c8069071e0f541fd80ab00b201540268017079a180c2fa822303c23c8c7bb8f2d127e0cec12481b502e61c5a0f0c0690156016402a804d0e3e07847898f3b1e6a3c9c8a18173067607ba0f0c04d135a22ea08dc9590012005c1cd93eb06561b6c2fd88e9073a180c0f0811b0d9e171a08dc0bd071e016402a804d02350e7605e838f00b20154026853b0a82046e7918f3d02363c321cdd3d30d9e01e41fd8373a1de0f342fd85c727a50dc61dd89e4823706c4121820700fa3a44386811b242906564148f12824703040b380db009a048c0ca433f8932136215ec16302a10aae255815084a31a6424641ef836a1c5a0b8c2150eb24ba2091c73d0e721c9c38a83710245056602c805502b23c5a090c0ab01360a1a08ec88d10a5024e001809300f604cc45040938006036c03d8055023a05c4779816701260f541b883db1ef2048c7b98725076a1c2c7af803302de0ee474b4093823a01540018171104e3bcc02c8f1f032201ec026809305523d5412881ef1f060e2c7af83b507863dcc74b833b0241094602a8ef31ef206e4283884283df059c02c80551e3e036c05680a9013601349178f39048602fc02f87610e7e115c9e281ef082e4ca426f86450dba18520f7c4e30329024e413816700aa016478f80db0156026c02687eb0e4a024c39480c1017202fc7bc8e971e720f0c7af833700660e2c0da8f831e56) (ReplayFast.packedGroup 6 0x2cb65978b4f0c123a1c25f8b2695bf2d2c58d8213169a2bd459e8b2d0d3a143420e85d70fc61f9c3e787bb0522490456f8e5d827e396618193749c830fcc31f49ff96322d145a38b2b16922cec20e85a11c824d14405879f13fe10da720c467164938d65988b290baa1a742d0925a9c6716842ea869d0cab19543f147918f221b6c3f5867f063a1bc41f983b31c660d0c208808707a11e463f5830915ce38d43f5831906120e7c3c886f10d362b4c5748aeb15de0a4420d850d0cfa1eec8448aec8f2338d43f5831d0612084c1cf83f3076638cc1a1808707a2035c11f81d10f222bba71ac7eb06122bca719c3b300324afa6d7c2f5027e0bb26b9c5b70a2e26ba687c5b71d7528163f089f98fe619324f9c6a50c161b8a4f4c50d0a7d2796396864f040e157a4d8c0d7051526be359857e935b18243068d74935318243068e0892ef047c888496b8c1218346d747ed820228123c6c47b0f1910ce34a86b10de20fcc1d9834f06a210ca0c5c1ab0fda062a4b0c41d2679242620e933d0d3a2422415c6b124311fb61f983a5081602c405080ad11c224fc3f681a70a051fe634e882a8fdb19ac4b087ec854f1fe41534961844e0f44948800d06d9256688784348fdb089c1e888e10432085c86a8077004e05441b4803d1a121b6c33386850cfe1a042e182ed0b120c8c15c87ec927f4a0c90c48e992fa202a472c10113e51d8602481e2831706ac470818b044e24541d9834306a208942a48af304260e7c5768aef0a1a175c3f38aeb15d21eec84444338d6210ca0c5c1ab07660d0c1a8818b0d2e150c2a4822b22be0f420c5c21903560ecc00881e3031510ce34982e30de9079e18e837283170e7c0d588e1076600641a18023002204440f38d09047e0ee403b8217010e02d40c585030db64d24472418b831606345768aeb15ee4bac574418b84261d840c5831708651d86109818526ea10ce5738af315da10cc577850d0bae1f8c57b927915a5079e0d583b306860d4447082e703ce089c11289150a9234241e8866506e62bb44ac8ae6877b143404bc5a9012d079e0d583b3004605440bb817f013a0ba4008811106860d441a788e1043223a411f8915127e1a5c2a185bb0d2642bc8af87610d720b6424681e7077a34e46d28a6509123d221dec3bd1e91079e4b081e71e9125862198f4892b32bac57b8af915ca2bbc25c85a706b241e23f6c4950fda3d2249fc3b3123300440f14915881e45aa474c1ab0766008c0a8817705ce04fc1a1835111c2084c1cf822b07724ac41b9850315e62bb45758af915de23a494e4909a21a1b0a474c50d1cb21ee2470c21700ee09f444d83b30032008c1a188e111d223c636d83d10d0a104c8fd82ec91d309f444d8077010e02d436d830711cb1a1417648e185ce0544462c1770665226e20583f30cd506ae44d81aa9177097c9b092be8e071c0c21d48a988f210ea450c27b047d226e0a590a1095d206e40d86c48abb0dd42ae48998c1216840db487f86b243820d5c1ab10f121f61b78d7a90f3429c257486d8c124502434c04907a11c1e383917a90bf175430487e510461b92128c1db0a9106ae12881aa8a6b20348c44251874e0eac03b825110c208640a7853484a30b9c36d867f0dea1a5417483a7042601dc1cf936304a2015c02c82d310da1a5c34a886910f221c4441887d10fe21ac42f850d0baa1a7420d8291111f1f3c3f1486d881e219e24984fe909f182c972484982ee02d229ac251004e1044043850307a2034c024823e86e74a0c37a41e786e6295c2328a708357079c36d8b130d2e1a540f381ab074e084c03b839f109221b412880d701a2104c11f81d10b8e14d472648498d2e1a5410c814f03ce06ac1d383ab042601dc1cf83d110da09440138049047e09fc59b8b33155a07543c84847820227e2421c553036d20f692c93508f2314342eb87e30f024b443c88530906b11dc23c8d6e90670d6496a48318d3a4292416c35925a120ae415880b0d8120ae3cf87e1086a20a633b85d6904f49642ea4807800624b23f5c6f70dea1adc1ce47c185ba0cc23d7c6b10de91e3e23b847908c6354a3c6c47708c6294a3b0c66b0cde09842da8642877b0dcc536846d14c5079e0d583a70756084c03b839f029e0ba417382190db61a5433f86970dea0ef4128802703ce035c0688413047e07442e38e4d0ec214d634a878d0f1e14342eb87e30f0214d43c8c359154a2c242d78b0a83cf0f44024823f01a609fc3a181e68ec32a9c58e85af1635079e34a86970b8e1d84340867f0f1e079c1be857e8f1f1a5c34a81f51679079e1ff81e716951e3634b869516762c1c2d38b468ec3397c74284e91cfd0ef633f805700b20b4c02c805700aa217c7208e39055238d20d5c3a7075601dc1de83b9011a021c0d5886d04a3085c0a680b4835706ac03b814f043221a401341ab844e053c08886db04a206aa3a1c2610c7d09461738743066506ae34a814d0356094421987611cf91d3e0018866886711843a784e509d63ff42198fa08e9f1d3c83884e71ff51d8672e84e91d011d663e387e68e9f10cc7e284e71f3d1d0e0bb81a887470f7c1d140df8b1a037a39ec18324550ff606983fc83c301c40f041038bee040a016c02d00f91ce6304928087ff163c96b40bd817a01f21e9c25925c5071e0e383fe836b0f4c0da416b8306))))) (q (q (q (ReplayFast.packedGroup 6 0x34240c581c1046a054401183b3127e2b9c386caed073e2be457b8e8b15d508d613e82390476226c11a83b30d0a008c17882eb030205420e0d29103810ee60018938838301dc0c583ab074e1c345c6814d029e21848df8753177608e411d81c107720bac133866a977746fc0138b9f811a08ea5c6c3a700ee1b6c13e92b30d061a1411c823b095e0bac046814d060a4df405a4753a37e1d4c05a4965813a259254dc6b30b112a0e2d9859b17912a061d983e707a129ee4f08d6109122a024f0c483090e29624cdc0b10645260627790e50d8125960a880a100460eca4a6c4bb1b7925161b3928e91fb1a74925482981d204223fcc00312a11fc6001894c8fd7000c47e477380062512219c981097627821e1c4791d261b1a0d5cd311d2234720c5c18b0356084c1cf87f9078610cc3f587f10ee6340468285d50fc620348c485ad19c11fc63f584330786084c3b99291073e1fc47589243105217546944829873e490c699869d1e4e2a323f8cd171a361fc468947eb88660f0c10b808f13b6084c1cf87911d9e1fac4b2899b14f61a7439c85d510522e8253dcda7175229ec3f1880d2122351253dc5d70ce219dc9878d451016204c24184030f6a1f1c27a8f3f0949266e4b28db91b462e9425c8d4109063d4484849659b3236745cf869d0baa20a63f1880d261d1fae04789db1d9e0e7c3f58eb1105217542eb8671115211e423e8d669153023c74d4829811e20a434e8dcb1d3520a670a8e7d02022a6a3f5c08f073e1fac414869d0baa1f8c40688a908f24c3c5dc48a9a68a16bc2d68b8c905337ac5e084790b5e20a436347eb811e0e7c6fd8de70d3a11e441486c488670f0c10b808f13b610cc3f58d091a051fae1cf87911a123b3c6dd8db71b361ce46d24433a5221fac1e18213073e10cc4548eb11ac617549218d249153345c6898d1b0a1a17543f187810a7e2df2219c213073e10cc68c8eb10bae143469347eb8786085c04789db04260e7c3c88d091d9e1fac75888a90baa384c7208101153122a603b839f1c62385c6c28477080622a40cf8199016a018c24b83e71ef122a620e808f24ca057c07d813f086e443c92047eb9bf237f46f48bbf0baa18243f087f31aba100c2d8864c8cf70a4415043c392ca0f0c67f8965078619ec3b98d310d3a3c9c52547738fd63a3233dc9651a2a0f0e10b808f13b61e4476783c31b62365c6da87731b410f0e04789db1d9e0e7c1e1899b083a11e47488e931c5a2f642d786c68787023c6f98df71bca2eec34e84790b5e4c3c4058e930eca1e7c33d8a7b02020a8445481d106aa08fc4b4826907f60f0a4cdc99b15061a7479349db80323a5a4cdc9e11d9e38424b2c9651336276c6848db293b7085c4ed8d091a5d276e20e808f073e34244ed8e2f1d9e3cac707499b9a1237d24b2c4330f2234ba3fcc1ab0316085c0478213073e4a4475b8ebb12ca0ed43fc899b1c0a3cf467a8cfa9ea3202c40987b50f8e4a742778f3f827e06340af4cf5842614342eb87e30fce1e043dd8cf519f2103c4b4866706aa162c2974cf5a11233d279ec69d011e0e7c7588e9124863cee7938e9b08c22a04796c40f09fd3a6e20e8e9a9e4f04048c64e059a0a0e7c7588d638bae1434694499b876a342469a8d03076a0e7c75892431a12023c1cf899b1c0a245420783a512d21b6c547810106da0b840238e529337107425c89610f6e1ed43d087c31e5a11ec54747f9842e0ed475d92911336358c67b869d04260e7c793840f12d213fc333835508c2162c3fc4f2784260e7c6888d1308f20f8e28683e30bad0ed675d827d076a226c00c83b29ac726841da8d1a933734244cd83b51a3125960d5818b042e3aec0478eb71e4e358c4b283b519fd358e948808f073e10746b18915081e0e944b484ff06aa118421a836d0f3a011c3d98161027e49026b1c41d011e0e7c79a8e210d3a3a446b18e9a9c43023c7108e1108f23a4c36385a917b13cd620e8d09073e383c7178f2b89724cf43db87b50f421f0c7958f2d89de10dc0c680fb24c93cae23d8a969e4f085c75d8995076a3452730c2e11cc120a64058e930fc220a23f8c5a10baa3c9c3ef87f09d631074047839f0fc61f9c3d087bb248204fc0b080fb08720d544b483e71d613c9e30489410c9a0d541fd89689d9f01dc0d1936302be140c0a291528fd7023c1f983b30046004499082e70fd53aee047807707e60ecc00c834312d2104c05a86db028a1a140af817b05d93ade1b9893f05ce3ac61d981611d57008c008810e9d371b14405879f0f6a10dc92080fb027e058274bc0ad07653a561a883b29d27202c409879f0f8e4a2a748c41d12c21edc3da87a10f864a2a747c7bb104a1b8a71fc35512d123c61708e3e876b023c03b827d24d6226c1da841311e2051405a4e8d8db619fc378418ba522062a745c69d08f249444b047738d3a12e43b98d3e8a6b14d44104e8788f2358e23e8d629d0316549a84dcb88f2372a73ec41d08f210dc3ce87b321123772720c41d12c21edc3d0843708ee360271ac5ad0d8138ce0bf80ef02a12cb633d843693ff035420b479186121faa0c5cd090316085c0d5839f0f2239044ff4adf8b42193a4ffc2130db627fc56f8b2d163a2c7c7198b14965b2cb473e8e35083a3a042ea869d07c53a0659f850d0bae1f8c3d087ed086d39f6233847d15f9) (ReplayFast.packedGroup 6 0x253625c894c9b7b07545ae4db98a26386a6dac6bb1b5f148c3494d6383aa2d9a69ac19105d534c6045836707a134be17882ed04be088a690c1d516c134662d38b78831722940c54c2785ea0bba1c8c399072e0e448344b87897e371a5bfc68f05d52df685186c093b7025c5a849098bf2145c2da854291c30a4c18a82ea87cf1a642114373884a08d60248045089106ae6d7912e831706ac0c58c290356062c1b9823519fd062e2fd8d0903150ed62fc8db88317272c0c581ab06e608d461683730bf608d448481ab13b6435403b83b507e60ecc012835111c20f9c209884b168d238618282610cab212c17543e78bf6190c111927307ce088c939866f0502463c5a3868b0b090f9e2c588e0876b0dcc2fd8235121206ac4ed90d500ee0e7c32a83e708260ecc36d802506a21a1433f8b47060a0bac0c883b4968f02d4111830705d519561b985fb046a24240d5866b0cce09e42c5865511c32f8c35186c310161f346128b8716ad195686a839f24e6088c0c881cd0db619fc1dac5890ca908d62fd83b511c208d21dac27d0bf60ed249fc421183d19566128c2f0caa309a3c5c5fd24d5062e0c581ab0f162fda0c5c9cb127e103c0d585fb03162fda32ac69d0b1e19546da493f83560dcc49f8cf71a0a340c67c869d09722d1c1fd8ce10b4e120c8739344968f06ac5738bf712d20d545bd85a912c10bce14982f292c34b4c9a5493f835633ea41ecdb50b1e20f2484c3730f162422454c8a9269524561ac934d11534c8c3e947bf8836370a0f3c1d516a506ae1b981ab0f1624243df890913b60ecc0128343115218a41118abb0bf61b6c33c868503ce4b3c209913092130c2437b867907e618a479f83b2915317ec74647bf8bf6358a3c5c5fb06e6276c03b8b7d03ce24fc8df41ab8bf606aa1e1c7bf0f1507060fe8588835734241e181ab06e6070445448bb820210da454c40f1152194c56548a9881e140c6b188ba83830dcc1e181ab081e242448a840f03822d1c3298d2e8383103c1cf869d038213fc23088a8922b2cac3298d1492132d243298d3083570f0c1b981ab073e31bc6238909122a383a484cc530d3a258425c847912121eec3da858b104a1f0c3718dbd09d924567458c6c83574a441b983c316fa070413e81ab1bee2dfc71741ab86e60e7c1e18915011e34540d58f3496ff10747104915966e2cac7458b468787342494883730786103c5bf8503117602cc050889b1a32245455d4d1983460a0a45dc9db00ee0ecc8b58011018e1b6c9b280910d0a0bc4176819b11752e1e28681d50a612dfe1e1840f0317062c0e08969011e0d0c11e87b980920db21f1c60d0d4a1b8a1e1d29106e60e7c1e18b7f170e0f8c62f8c4b083a3b3c28687b90f761f94921821324e62fc414886a90cf90f8e1cf869d1a4234d420e8d1907c63dce2338c3287c714341f18be91e770a44748c7ff252d34d662084790d3a349e362880b0f9a37946074d2198863a2c6274d19883a143434e896109721edc3dc87bb0f9e1f94412828f24864a248974b87989a31d41cf8c6118b22e1c3db87811bca30725c3d089187d2dfe1e18373073e30245fd8bfd1d16301a1e1c3c304fa2df21dad337042e0ed25bec1c103164cda1e1c3c316fa347c1b9839f0382062c047823d03a2349c68c89610f6e1e04968835919e12df65be869d06e60e7c0e0818b011e08f40e88b870a1a4c5c5bf4b878d3a3cec6f04b7d8d3a0dcc1cf81c10316023c11e8e9103a2344c5be850d262d0f0e69a83730382023c6908d291a362e1c20e85a907853d46109823c9e7f00941114f3d802242ba516cbf3187e047c5164f2b827e0bba48ac077081e245436d8503016602c444d86850652441417581510042088a767cc4b12c2315a75dc0c7012124561d98011122a4d8c0484eb78cfe1a042bf43738bf60dca758c3090cf13a6e10992729d2f0a4c93983030d6a0b540c882ca9cfb07545b44e41862e4afa716c4bb0dc5385e0a6831d095e216e34486f48ea71f5c404437390b61d4c43c83731575384e285869f22f1384614886ad0df9216e42d875310f22afa1b4c54b0a8a0da494f4df983aa2d5a6d9d1a10cdd216e948885b0ea621e46848ace90e304044fa485b8ea6216c43c8aca90b70e9c3a980771b66103c27f850310f21184438885b157606748808e110cdd21c6207850315de21c46fc4db38ea621e470983a700ee0e7c42d8abb158a1b6c23c86830d0a12bc0a691011b66084c1758e11060a46e433743e387c649ca709c879158d3846286858b0d8e202c3e6813b0a610f8e10983e29c0b02149904df98db64d8c342819d220202d433583051bd537ce20785029bd709841754de9a5121b926f3c40f0ccd37962d3934c9b971ac43784dbd87f618143334cf58d3e33d26dcc5bb0ccd36de23384791b8d358e05980a11ac536d6289860d0ba136ce56392430fc62b44562880d249d36c61f980b49ac70a0c44d4d458a2e16d42a24d3383aa49721b9c30906e5347634590da99eb163c3614bbb86321ae437a4b8d83aa2a8a576c293256d259634882ec90f3052c43c475383161c5c0e0470d8d160bc233cc6790de907060c581c1046a1c3420785030db62bb434282f112ca069a386c18b038208d4573818b0ea607040f38d09046a1c32576c17702f60bba3a9c18b0ea624e642582f08ea7)) (q (ReplayFast.packedGroup 6 0x473c7ea8c3b17de047c51451cf83be3f548e78b5917ca4536354914ca39f1a9c8a68a07023e2d428a6c6090b4a1b8c6dfd167262528b64478c630c8e135c74792951b7e223474b8a2d168e077c73e8fd4a0270bb4697832700424cf25a3d2ad025604b48a690f900420a6c05780b1168d36fe25b8c3e98c7191c4478c4718c64e746244c63989a44642868c63103e1f348094c63a56236fa447ce8f0c8e052c9c884190d1a1a4491082f105da34bc00b830705ea0644109814b1d2e43e49ce92bf074e1c6425a91f507ea2a6c44791cf18722fb49cb8c630d4e0a4440f850b0ffd473e63286e9a7324524374488f98e631bc2868c6917e61ab43038291111e4e62146c28d0ba5464633984a09e5712e428686090dd23cac3715041827e1282809c53f16b53a3e809813f273a496c747939a9b7f41046df8ca10c123e5417a86e8a0831a9c8bd86e305ea18247ca8cb49d1f30148208bf917f6300c35391990c123a3a890c6a70d52329288cc4b9239d4086958842125e9404e94a8bff24b6408414991910532191c26b92952736446417a9105013e02bc0d6815f22420b5c8095119a736496c8108293051e4e7460290411806182437488210ee22f7c5fc8a1d0d524462537c4b9097629ba809d04103ce404a820c4b920814e6e3238c08a0434d84176864705e24e74810869525da1acc17a821318124e5c40f87e118064e643068c00a043496c8788d2f004a0084217843f21ba191c92d84d7204230229ccc50d0ba540865fc81e717ea2fec23584bf204145b628693130ba607548b64c658c1a31929cbd17b1876213c61b52eda5da34ba92dc14b0c8e4e443488d2f001e10b4212925aa72b0eac8a35391829612cc94983a7184e137a9c7c3bf02bd191e32390e1029643929bec1d516c9191e34a86db0bf6301495a929526fa2ffc6018bfb17ea28745ef850d080612141488bf90d5e12dc2108646a70f168c2d28b54a70b03340b15381a68627e29bfc3590b461074454537d8d621a540a5937d084a18ec98084b3128a12d41d5888d228e4daa9bed2b50d62123c96453758a261ab4303937383da157a9b7d11507f21eba9b5d369244234bc17882ed001e005c010825f03960c7405a84251c094da626983a709613a2e745845ea6cb0fc426c535fa4824d7c2e85361a52a2ffa9adc59124b94d3635892c8a69334bc1788021004a10bc0e5533d82ba057c01f810ea647099430852d7a5ae34dc2378a50a5c74b8c6a4846914ad4c8605084de822731d40898c3ca137426c36253178d42494a31cc5170c714c2e059826126094c260a283f909b14c1626c86f6a5ef03cc09547fb8ff613b24a3c003128d4bae3048ffca5d30d541e452e388ca11fc53852d788d6121453152d3801e008408752d1897627ca3fdc7c70ff54b360c892b985720baa219c4331119273617889cd05d94ad618c8f949c1b181c70652b18c121aa437150e186124382955c32322094a8e1fd84b509d94a860809308a53f06cc003875504294a767938a1ca353145c2a34d458bf23512252c49f2352129294cc10114bd4a5e304864ca51f1a5c28b92b4a503107497b524fa502493a913c479244d4a2e96686c2a50311ec23f8d6481cb1aa4072527985221a8c1565251a4a233e2935c2ed05de48bc14c91eca4b7043c878525189063382927ca8514be11dc536524ba2f6447c6564c278146309a924c3f109bd48e6001883aa45f01cc00991aea45716b450a4dcda28e0baa0e7c017039e087405a478f9b9a1e3c8d0807b94da01ec6c84dcda456489c6e651eda3da4632915cd891b4a11c469c522788ce11f46a4522180e600746974dcd9aca11946e650e58d620c2484c911507f2136405190e4a43f0fc41f98dcaa35304fc8d4521d8a26181c2e952158c121aa487551ed8156088a878d0f105da05ec0ae51d985d60ccc8e3c2552363032414351af85da0bbc03a9146a35312d468e51a780e601d417751a1890e11b42418a52a323026405181ad260546368a3802722f3052469750cd9d9e05248665157a2ae11d42448d48a2af295c2388a70a19b3b3c86681450251454662591991879451e14c829b004d31ee36286a30d4231ea870c2ef05da01d434590e0a28702cc05082869a3b347484c511185ca1bd2886c309066143ee18487c0a1e305740b080c703592a0654083cea1df0f3c0658416a1cf095411150e58306309a870c309220a0bbc86ac2610de5328e35086a31945433614983190d7234d416950bf89b20fe437950ad85d61c7c349509986121bd2848c60927cd41e634b82990a3a1a4a838c5130c1a4a8c9725069890e120c52d50558bfe3422795c67305ea174c25082131e55410e0cf8332a08312ec68350398bf2342281bc689087a1b427ffc30305264d6a7fed2cb23113fee30585950c993f162c285811f430fdc1be4c27815e062488245158426309a260c4bb08da06da0b8c6090d52462484e880b1022202417b82f90fc21c0484b85d50ba2193c32684c10a2a030c0b84f9f827e12927cac6b505263dfe17582ed032205140a4935a9eeb07545b14f3f82c205741d3923e9e6b06340ae4ecf85260c641764eb184263a36149831905d53a2e3d687b69c3b38742d085ad1ad5387670e85a71af51e463c88eb09c431a743518cda9c1f17fc90d4dc7844649ca6e1c6050cd1) (ReplayFast.packedGroup 6 0x10843ff87ab21ee28aa651c30921c2426498486f29867052c87093908397072c6298fdb0a1a072c929918121ba26a465192731cb243341098191028a3ffc34d86bb1866310462c8c51097e183487286e299471434651925a9fb7072c7ed52538396314c28681130396494c34e925b812e2d72929c9d103963162925c14b05d93dce7b98c22a39f12fc0d5518183962ff2854c35f08910f8e8c0845e83970f8c3e781ca9cbb168429a90908f9f121c2368a2083971f3c1f181cb1cba12e434e86c5035619dc04b8b629cbb072c3e783e3180631bc6508c3883971f3c1f1850d03961a7425c8899012e1a745038b651e4e22945ab4d878d8a12e46c34d0783561b120e5cd070a1a1f3c1f191cf039630fc2108bf31cba3caa0e5c6990932436c18490cd194205141758a2117ca084c9858f3b2152088c20c880b03961f8435b85d3186e181c4528c3aa39f14348bd90cd181145ee5fc84211e762f7a8a8c41d0357202c40487b5212e06ac2504ca18d42328288cc44702a64bb2650cca121b53a2e10987e12731361e4048813212e1f1c89784ef05ea06343e04ca1827e494a40dc69d103525ce17a82ed027e3caa47ec9730a611f3e1f187cf21ba23f45adcc470d3a2d6a47ec3e30f9e437447e8df71b8a14343508097178123f61f187cf21ba433465091508f9f1f3c1f189a91a0e23f48bd92731cb206440a28fff0d76311c6c391191d1631128bdcc471b0e14346108be7186245e620d8f3a9d1718342c781b691fb0f8c683814b05da45244e8939105ea10647458c3922f623f44104e8b8296396434e850d1e76276a3e7c3e30f9e1a7474590dd22a3311c5adc50d16b53a2e3e78e8b17f5361e23684791b0d3a2e1f1814b05da0bd4745914988da11e460f4e8b8d3a1c1c5fc4b5b812e2d6a6dad2b71b6a46323e7cd0721ba2fea1f1d149093210cc4d48fd50f9e43349398e59032204fc0a28fff0d7631d425c83e30f7645421f1c82518da0f8c63347cfa29210cc8bc8e8b09720bb417a924b104231b45f88c3d0a1a10843e751799faa452421991791d1704fc61e849908423a2a8bcd0db18e94526089843321ba312a382c3190d721c1286ec14b05da1a64212863b27221bb49764f2b88da4c5a650c6a10d463282683c11313a23cac63784791a0e39f47274f35989a10745f9cf3b17e53cae4e88c2e9caf0e7c24f4d078b522da2089d0dd0866315c2198d0713a23f5463a8c6d0a1a044c348868505262fc49c88c4b083a1f3c3db87e310423cac8fb8c70822710cc63a81131896107425c8e57027e4a043db87a1254228aa3e7c2910d521f3a72bce5905da2fc417a82910d524bd488f41138866052c17682f518ea044c61e80fb1e6a395a890c9d10d224e4287cc5fb07a143968a485d293a34a544e88c4f21ca274494a90f921c204fc0a59121219a11e46218beb0d46494c61a514d8c4e373a890d29513a2309287cc9d126c143964e890dd88664a5462f50a3818609ba810cc0317f62f7c2869013883a3cea79fc62126aa19a48fc866692e71f444b94e4f9c9e1b1a4e8c9d1186643344e88f3f1fb6119c20d8be91e7614346294fdb8866315a79fcc2313a3274486690e102963cfc7ed8479202630e42868c31083a2f9479dc6a31e75404e23c90e1029604fc3509253188e106c350850d1e762f9a7f5c2130c0a174a7edcf3f13a24334870814b027e10cc61e841b1d173a2c2868c6c9d1745447458bf09e7f274486690e1029604fc60f8c290a1a30845f1842123323a2e51687b69a0f10cc61649d197fa27445fb8fd508f2341c79f8c030a1a2fe45ef86a108360a443ff880b18f5341e23c8bf91806301435085a11a0e381614f8e8a93a32fdc7ea8e0502963b3c23c8bf918062f7c60286a10836143414885a113a13f562198c069e7f0c6435c8ecf17761bcc0a28e8f8c4e1362702d1f70d0a052c9b492211352437417882ed1a5e064418e800f039a38140e74e8b8d82393e851931298c71abc6314d0788f21b14405879f248a10dc20e8d069c2b1acc2dc86d298c7047c6314e0d8d5e0a4433e4dcf8c52440469ad0430169318e74584a08dd3052c212936b096625149ca4433a52a10cc62784330dd2314a382c2931a6a156a374c6e918c6439474b8433273a31642868c4118662fa43828c54935300848bc47058d4e108425f87048dd3052c286843318c63a5c870939d27221064346869121f2488417682f11a5e0bd418383050426064400b80b5074e1c6425a83f907ea2a6c4d486e9273233146e78a2d0fc5318e2198bfc968f0b5c9c449a99352383470a4a2d85221abc3e7488f827e05723d8c5a5268d1c16148925a8c8f2d5c6158be303aa4532219ce8f0c8e4a542198c61145a135c4a68c431d2e44844478c3517d62894210829108de047c87b8fe91fb61ec4367870503be2d7c7f582b104123f52516d2951d1e3a5c890864727221a243488425085a052c6978017001e0bb4182830705ea4cf4809810f031a1b5479f84610e3212d472786e6911f4ab40958021053634ba219c88f18c6191c26b8e8f145a10cc63784b9273a3a5c5a38c3918d62fb4513846f023e3fa47ed86cf270e3faa516c88f18c6191c26b8e8f252a28b425c888d097214349ce8e97168e473c0ea829d16ca2d645a886a72041496e97a92b0a39f4e7425c8e9703be))) (q (q (ReplayFast.packedGroup 6 0x2746342811323ee0a4c14d82990d1e1a2c60181a306120cc4199918f18c5191e342811323ee0a4c14d82990d1e1a2c62c81a3115204fc172814b06620ccc8c78c630c8e328420e89d1187631cc5f78a231451274620e8c3313a23072650cc491862303c20d8c328c8f308460f8c2f097e191a631d11526de096c31e8287010a10440b18507021e1b3c0088fc498b31a1408991f717ee31645fe4c5b89964a4a2aec6070ab9316668482930d161a440a5929309660efc0af84f925911e9e08087a693f31f344fc4bfd97f630149bf8bf4854b48841768d2f05e20ae40e681ce803300649108113054a301c0d1893f17fa103c2fd850318ae138405680b307e20fe41fa83c9079a0706089840f0bf6068c2818c5723ee19fc879808b010a43041b685c3004a371c0e04c57828a309a5fecc6d180e315462b8c3d0d4e2ff43048c7098af24fc62543e38d4e0f8c3714c559bbe36ec718841b18663612620c13f18ae155a534c41b0d5e047c631845f027e1eac0ae879f266125662fd81130296256400b8d2e945b1a9c3548cac92b3052c43c82ed05e243f426484cd257d1f1635484bf0842047c1f192b0854b26a43e28a2d1d2e22a409f82a518de29a420e89591803353c6458a2314b529a66c68c9918b229a2152c7c5145a4e741524a6b89c225ae20485069153044c0d1933c854b143474b8c4112d61074535869b0d66300462a8359115210d499285910f3a375466890970f5212fc22f82a5223d31566a889ad17f9300620e8c3318a929ae4b5841d1d2e126434a9349027e27445358359115216ac5b24a6b9aa2323452e8a23897e318a4e8c41d186618244e88c0c92d7288c34d86b312d63002511ce9709321a549a4813f1446363c64d8a6b18b312fc629c42118c53106617841d1882314a516ca2d180525664ac8c3898af443c2504959897e0d644ac84a098a7360c1ac88a90b562f72516d39d0f8a3014516841d1866314c34d8c1d18ab18245fe8c0c98a728b420e8c3309321a549a4813f18a618244e88ce298a71074620cc1d18670d642d188a8945b4e746808a2d0d3630bc3048c01983e2ff625f89d10dc604fc40f8e8b05e128b624c8695269204fc6828a238c12307c4e8c6a7097e10848c286e28f8b4e743e2893f1d2e274462349e1814213824e8c50d17ce30846268c3118921aa4304841b145a1f8c4108de9273124fe0a582ed060a0c1c45847c58f8a3e5418a831711622fea3e2c7c517f522c69108113029634bc87e8017016a0e9c26487188f8b26a4089814b139a066c99e4773863a0514176471f863618a437946e9899e1bda0d7d27f0de1006608980190d621ae40d78351834643ea0d7c6b1180d006614681131352488438f8773180e22c4089939d0d2a4ad491089a9051a4d2400c86930a1205141a7831b117e30141a886e90a52300c0d787c4917f107449f47c597be30045fc82910d5e28b42c6860723861f8c3fa864d2732193c0f690a28ee70a345fd471f8346438418490990666051417586f3099e064412a871f0446005c01281bf039e10cc21783b3010a0d3c36c83cc8dd3044c0a284330a46463404586e9099e49ec74a8163008e1452374c6f10a0618d493d45cf883a10846c84351868e0d4428a434fa15a1bca00cc1450d1210bc00c8347069e14542e5c31b21aa0baa28ac433079605540428503099e02d2219c411081202d2146c1132442052c26582ed1a5e385c18d801721fa4da405a411382260a3494a8c4e851b4a540898c5b252a1454374868b051e1a4421981131866328c4f08c4318c230d434e894d0d8a108440588090f6a1f843ff90972112173c2e5828c8e0f495c27746e9a52a1ba428a90dd0866044c3b98c43186a1a8465084b70842341c63046e982264a54383843313a21ba4630894d18861a743628c25186a106c0d54707a52a044c21986e913a2052c17682f518c21a743838c348ee7121c51246e99b6e11b46c5451582264d82219d295022610cc62f41138dd2044c62941cb8612438437981452299044e37487730226288c2448c1082271f143b981130dd2072c1498515117e2fa46208c5902e2229462a41718a1a3cec2d08899093605c228ac7c50a2a1dca3e2c1cb0dd21f143458ca317f91f16374814b21c22ff23b9c4330dd2315a089c77302261ba47b9477382261ba40e582930ee614346118be9202631023b9c11313a2145637481cb05261a440a59293096612d41cf8be918b21a8c28a46e988661ba43b99069152e12146be477383961ba48729121052610cc3b98e211806311c6c38c6e8ee7072c37490e505261a2c219929518060c2487090990de601cc0a284b507f21f040c684ef0f8a1dcc4068dcf1c3a1b1a890c69102964e448708c02a1cb1ba42198c6c9fab025c5ab4b5b97ce2f8c7938a1a8f9f440419a45158d8a202c40487e1212e490c28a912e8dd33f540e582930d161a443748c33194643945ad87cf0a1a30fc34e84b91132025c89088a517dd448679d842116b130fe61f842117e52d6e5ad8c4ca1cb072c34586e90d2230cc6518fd50a1a0a4c8a48fdb0d3a025c5a88b5922f22d5a7edcf35185d3a4620e8e908dd31ba47ea850d03960a4c5fd87cf22f51ba60e591210d224e44980868b0d0a22c43744fd58a1a072c149828f0d2210cc7ea8c3317e230f462586af096e) (ReplayFast.packedGroup 6 0xd54363880b0f9a4d2c7ba8536839b00642eb81c1017a073426d8c0310da14349be88fc90db03ec363867510161f349a58355088a1a247bf82f510da39f22ebc1c10b4230121ffc69d0d4237720e6c1c1073600640e080bd07fe0734601850d0d8e202c3e6934b06aa111420c8f3b17e62f9c28acbe517de12fc44c43ff817a006433e83fe89b7038c1ffd22102261dcc45a831b0a2902f600c81c1017a300c8668a9b14520ffc3638809212e302460281b717f10ffe2d385a119dd02f605e8c02836f12fc84840bd83820e6c28681c1003206dc05e88fd101607543e6934b06aa112420c8f3b16a10e6e2d385a1183106de60181c10d7e00640db843f020e1a641cd867d219a10fc083869913b6046c2de82e120ca31945ad439b8b420ffc4a389da836f300c0e086bf0032044c16d8a9b01f6488434c850d036e136c0a289d10db60edc33e80bd0866202c3e687650fc2175c1cd82eb042606ac8b68e7c87371afc0d5839a8baf23f415086750b4e0a4464644db8d32260a1cdc25f04ce171c1cd41b78032070435f82db088610fc08386990cfa06dc35b84db07fe43647a6434f8426175a0dbc34f063606da0e0c0190d3247dc0e04a6b829612ca0e0c1c1180d00a653580289537044c0a5863b05da34bc17890fd18ae132400b92be85c7066c0a989cc839b052c31d8c57139907060e081cd0d160a4c96441cd822607041718019039a0a960ef8f95062e0c544588be3022634247ca8315062e22c435a86d505721a640d082a509c20fe488c868d269e44ec54d42a5822613fc014840905492f8e535850096c70f0428341cd8226006468481c10d320b8c4c180290296051427080b308120fe41fa83230a0e0bac0a981910446111c22581cd206e2a6c2e04b5b98e6181c63445d7873e175a534c09f013a0c8a511c69126024e5425949dba44236d24e8c44302a6055c28191590795260e08989cd184e066c4c142e38382044c00c86990db60b8c45a8691088e11144a2835f078249ac0a98506916b044c910877305d61ca410e82610de61a24222894506be47b2394cb5b0a2900a601481530a010b8e08980190d321b6c0e08319116a1a44171844525be0f0427f872913a20b6c81f8c6d20c2173482949d18d164b2245ac31d0636044c91085150cfb000c45a451588660e8e27f8507099e49ea1a9c353228d0a3e1a08380851b103420a92ce839714342e841c1822600642458c06836f044c910877308660a34976869302a6145428183f11d2906ae2d385a90b422e5a014c44b078213fa00cc0190d7e00a44e881ab052607020d5c02913a2072c33e86450356044c00c8e211852311c2078653096a276c1478c6f1446107436081b7101620243da897d0ffe425c24f83570a1644bc12983a2944716a45b149db9c42311c20e8d0718dd19f6089893f053619f24e8c029039e06ac00c89d118d630a471085a10d82202c4be8359182d274600c8029116f1afc3e0c3510225191e25f89d08397044c0d181cb0d0a1a2c32386da839f0a4c53441ab83561a148fb8113005206ac34286db05261a2c14786910a1a068c00c8141039e22dc7ed89590d3a3a420e7c50d06120ccc37982690c0a02f440588110e022b7c4c387ff039e36642108d8e839f107420d8dc08357143401480190d7e24fc3e081cb03823f6c34e81cf1a4e276c089840f0356423a0e7c69d0a1a3f520e0c9a902264c340d192731cb20c0c0c88145066609e4140822303be003c00b81cd039e043c20681630ca60fc41fc83f50bf607041e441cb82264c340d1830914460bac199867f04f2072c5adc01704451f06014893f0a1a044c0d180190f8229a445b8f3512b21a7420e8f3b16b522de2868c21185622dc5f181711fb529a64d48113034649cc181833304aa088c8ec8a2d801e043c0b147c1822600a40d180190d7e0c2486687c09447044c98681a30ee60c24175833304f248141118653002e444a4accc49189a16844368a2305ea197a014cbf712b20a4c34880190d7e044c8108c5b005106ae2fd841d101606ac3cf84b5232a062c9744959945a29a400c8bf712b230245fd869d253929a600c8a6918020a348104a6999fe0a3400c850d14d23082600c6b906323dfa5fec31921d129a645f8f3b219a2f8a516ca2d17ee2ff46014a2d8032052c14682ed05ea301460185a110da3022514cd1b1a2a345c30485a122824d1417a880b1d160baa511c60925964d124e8c42121e9260e4c1815e817b1b1436386a10d461684655401980321a148fb80bc8cfb068c0a5933c8c8f0c2419986570de502f600c864705261a2c342828f0d22044c60381a30db630b405e814118da044c0d1850d18aa28b462585cf0dfa19f43ce87bb086e03ec0b1815d078a04fc97f86528283052c9c784b2817b044c98681a318b64384184909909a20ccc37984b50c0a096c05e8ddb1bea33645348a96817b04fc2868c4b0b9e4d7c250839f0f6e1e848ca843706aa0404429851480530a4c14d86910226052c94984b3099a01dc1d5812f255602ac8a382db267a00a404584f909f63e4c82b8fd91fe202f48e6814091530b5c36946478d0a044c8fb82930536191c4e88a23034622a409f82e502960ccc1348c29188e10746378c0106b246543d1879d0e021ecc25084b5097e194c6ec83fb0b461942511c6471805)) (q (ReplayFast.packedGroup 6 0x2ec01647ab8bea4cfa0ecc60103b118e635986388f4309ec13a80b4886b341c51d8c71196a2b742818ca90842141c23084b5086a336464587a10f6e128409f815d1902310486d47a18d42203471a8cd71b1e1b0221acd8b1952122c64c841b1916118451d8d070a06342425a84cb196a1eac25087b70f4210d41ac85ff198d1eae47784d111da1eac26780b51902341c09f8cce9b1728ec6838506999f0c24199827b21c11eae51d8d070a0e36d431b8ccf1b6e32a42658cb5084212d451d84610916322c64c8d8b0f5644aa6dac0b3013e23bc4768db522291486290837c947728ec6404db78d621bc413387ae947736dc3588a3b191632a42398411081223bc4768c730de61ebc26884f7016a18dc667838300c60dd47b44db79476322c654840f19ae104420483fb1a0e23bc4768cd90b5a36dc40887010ca209a46408c73066536ee3e685369b6f1a8423a86c09b6b31cc6404d998d6e18dc3794d91a6aa188487485b523f219a26c7c8ef11da162c2d3859b198e333c2fc8d8d9e7e43a26c5cd070f3e1ed428184b5099632d48ca849f06aa0d641cf90d1198d361e26885029a4f03548ba4d1f8de609842e582ef01ea0542683cc8103462b72668c62724f932f61978ca184b64b72639c313062202d2620c68b11de23b46208c7319422b72651c3110de6096c8bf4ca183461344184910d0de645fc12d91cb0a0e122c16e4c75834a0cca639c68b213131063459099193203ac25a84cb196a32a408681a3021e107401f815f188228ea638c4cb0a0531be7438d3f09063682450c083114131b605780b10c7d0f3e0388077079d31a6039807709651efe7af87bf1f053196039807501460294901922e98c7146c1b185428af715ec3494c5b8346058a62cc6bb0b0929e68a38a79004d076628e81d90a8931560b1815f01d24b12625c027029246ba624c61f180219aa623c61f0bd130fe77593b91d5130ee30c85e8987301cc03a82f08eff01dc3bf4c3383120bb2614c3eb09bd309e04c80a5050530268638582980b137c2584c0184aa096c2f44bfb85ea42725fcc0490a852fce057914e97db008491e4be386060b723bfc343004d1df65f18eb48c27184c3bf877c97cf09f411f4be39da22eae0988ef296e3396416e43538d221a3c1a949e1813a27825b1c26303fd2d6e92484b29537099c3214a638192298a3dfc38b1ed1173e2e787bf1b35051e0a384ae94f304140a490f094ef1aec14a869293a3274477f4a75a342455a537c0f30d25298e531866a94af0e3c7a14295852a295a531c09f0142190a03dc35100f527464e88f2e94af0a5c0134a299daa115c7b64a2784ca07fa511ca2314a2121c69c4a23890211e452b49db8d3a426a06dc69d01b501ee927807a93a3081c78a49b5936a268425b898a935312d41524983811e0f324acc94719e2340c23b8d1e928f494423e847919cd25165378a79097e29c23c6c78d25ad24fe53f88b9896e29da45bc4bb09722eaa45ac047021d1dc63b88820913303ac076869290db17dc68447c58b6e4cb23e0c5b70d661612394c297059514d66608cbd0b322dc228ac0e902bd0b8e5e381ed1c150b3e041815e854b14d49f341cf860a47ea0e6c14505dd05c6041827b0475050653f847f1abd00a600c8461022605040d180290a0e103c0e781708337182487541718032050408984610346140462b8507081205c4270814b127e057c34291da82e3044c0d1850708220c2419987c11382481c88a41418032118408981cd052648844d4814102e217ec20791f70a0e13fc33f81a103360e940aa82f11a5e0bb40c8821d002e47d4094866b20ea0b3a0b8cc03003211840e681410e5205c43e282e3054a3062171c4710a290a966068c0f097e39720b8c01908c207340b88c0702261ca414982a482830a4c089814b028243f41788d2f05da102400b8e408283052c1788d2f05c6087445840bd828202f423f84691aa51ca6149922102263a3418c87970ee6098439443a5879a45ac1d290c48f8b44e460e41cd839a141400c45d788fa122453145058a0a303428ac489144114162388475143d0d461a8847d08ce30321a8cc1f08e2302a0e6c1cd180d0b8e0898c27033614120e6c1cd003211840898d0902e20d44344868b088e11141718b6286a311849644171803205c45fb41cd980e0064230934c83830514270417182e228842328a1e82e311fc2348c0c8283364453684731a8502f652f846514e9006608980190d3202f436d81a323ee05040b892731cb20c0c86681450666095414380a109c24d8a0b8c113003202f40d186990db605048fb81c1116e05c46238e211c3a1b0440487a918de2fb461c8647144d05c628681cd12b214542868f3b084230ec45c8170839b30fc6264141884a05020e0c019017a044c98681a30d3247dc014848b03820a4c9398e590606433449f8145066609543f891d9086627440b141c1822600a4245869923ee1fc40e685d70f8231b40e08c4a839b044c014848b127e0d44636848b1896122c34c91f7038330f463a8c7117e21f14515402982261a6436d81a30a0e14041e083c518ae11140af8691084a00a418488b4817b070400c80bd052619f42eb8c03039a2fea2ebc691128a052c51144db9902292c08f8d0c839b14348bd40bd80321a648fb85d70382006405e81cd0896) (q (ReplayFast.packedGroup 6 0x2df66f2847d16f9386630485d29beb1a8c9874de98bee086c17782eb0d1e03d415585ec91db147c4764ddf81d203b42574ddb881e0f226ecc6192469371e03a82611a4d36d63ab8a9c9b1f046c31e83f90de9362e1f483828f6712e484b87b323221b8a639cc730de9341e24586d0996b18fc8f28640966b2fec59a8bcd17b616345ea4c3b996a19425fdcbfb18762f2c2ca8bc899b307545f54c3b8b1e16845e94bfb8b3a16a42d78e18966b2cd471185991c352cd62c985a51c4d1cee2d58e22832f02e40b7873b032d2ab699380b4940b3b1409a8f3893cb3c2409a8ebe8583080c0ff82c1226d2686010810893333dac24e8f64932b13dc0c38447085204a24c8c49902a1262e35f85c69313093c38a497ba38249cc16e4973830e04b2435c049004e0d8c435426f80da01ac7c541b3836609ba3c3c7870e250d4e1a982ea92e32b6455681ed1669259628b85b70a8907160e2825d03f9254e0bc815c92a300e40874937825a04ac04e920e83d717cc0f54925809e014415848f98bfa08e247ac3af0965237e26584ae91b7039c09548d984ca080a469c185025922be3cf8556911b09a432848158d3e2052435c04903c9218697a86e690b317d468448538c1649743ab87cd05ea1fcc99a4843a13a3ff4420c2f513c920fe0ba883987ae48ca41bc89b0c3a179a411c7dd1045206e177833302ee349a3abc84f22ce1cb20ddc1bb0eae08523adc0c307ae1d6a3fcc50d0fa21f9461d85308e8718245fd833304d23ff239bca050ba11c1e024877e8ab315642a8904e88731f343cf8537053e10e2376c2ed0d0a0bbc03a86db0bea180c88246bd843e085c089463b82ee01cc06a9152880f030c20344e7a26e0802227c07500e208dc445444d8bca1d0a0f5c5190bd1046630d866881b7186c2f4404d88064e0200bcdc1009a005c1dc805b00ae07ac22780db111a270485b84b50dea1bc4273844d09ce223400183b9023213a431d811f107518ee02b93291fc5139e054809b27c1036e1dc80db09ce18ec0f5811f107118ee1dc81eb01b6139c227804d00b20c2466c902f0552411206dc46d01b5139e22781eb0546015c16e8fd8889f07ac02684952472047c00b888d096a1bd417a83b9096e1abc0018291055e1dbc3cf9379125a24dc84c863b10c107ae0f584b5111a01341dc80e3106e23d484a880b0f3e4de446c8699115e1b6a0f5c04d002e426402680e311a5046602d80571fa2115c801404d809a046435f8494823b147c47741199b820ee44a88119015a02a426f8017111a047466c88f50152016400a8fff1249047602b811d265623d208ec05900ae4f7a08cc44f0771013600b83b900aa013408c811d03d6113e4298d8b111907ae2378f48823b1b544c4411980aa046441f84871e91046602a846d1e91013605680a909be0ee43fc844f009a1fe408e912710161e7c08c80ad0152137c9ed8971094e254c41f8101086e1064435411d9bb201361dc87f903d6013425d846f023901360f583b9023226244468971094e254c23d804c83d71fe408c80ad0152137c02b805509ce26244468971094e254c41f81011f361df4054809b00b220fc0d68101064e0b547e181eb1f65139e1dc844f89764f1208cc015001204649d98109131602b405484df0c7625c49e2444d889e11342738fce8243052c4b24119802a002408780ad0152137c00b83b9023225c4446812113121af437688db1b1e1c1a376c05900ae4e4c35ecd8f1035048608c8971015a02a426f93c4823302b405484df084a005400492930211036e237885280631a2c344814b24aa4a4a00bc7eb0772341c01880170242036c4c589a110b2108484a8f2b101204fc3d490f71cb223e206dcdb5024202b4054801709be00c41dc8d070d7e036c24a884281b71afc34d8841212a206c06d880904a61ea435e86bb0dda191c08c46ed80ae1bb446f46bd9036036c12986bf0d3619fc35e82a302322644305860d133226ac4ca4119a12a20243d484211e56117c08c873690831a2c42089731035210e02d8059207a41fc421897b0d76236c383881a9b6b376468341218772341c6da81208e0f016402b903d05523fa2376c2dd2655048605680a9002e137c34481211a0e1afc00a80092526042424a8446824302b4054801709be00c468386bf00aa12447c040178cfe1b6c6e386ed07721a6c6838dd90d8a204c3e3803109de063419980170bee17c4090401787721a2c055801705d6088c1148706915f180c4574dd99b6a0ee26e3c6b70cfe02a400a8d1d061219e437b89b502a202b405586db0bba18f4441c423022500c601888829b83000c4984db588da363e243883e806312d435b867f06121b6c01886f69107363c1dc84bb12e212d434492931105363e4b884b50d1221ae949886a936b19fc34484ad0db617ec3c848438ab2210a4b8c3b9136a12ec25c897092a3000c4a84d8b90b212ec41f4d078772000c3f8888d0d62254649884bb12a1336615182dc998f11e48c14cb59d3a1b0a654c1311ded326678a85591e85322e02b80551d3d3106149926c98774e640e88213047128ee2fe827d0cd11f0628b805b00b21f024f2c269065d1f26285881f1042208c3e687c90e02279248dc8ef04362dfa477c5f724dd037e35280de91db17c461d47b7811e48a20f0c5ff123502ee0c481e0805b) (ReplayFast.packedGroup 6 0x3bc97782d29edf186408e4f698bfa09f43374f658c3e47ba7aac36708913cee33984369e53180c11f4f1b83223e2a789c0230022042258dc101163536c603b805904ca36c2788c07707e24b6a77ec1a901a60cba77cc18326c93b1e7a48ec702663aa2775ca270bd13b7e13e832e9db33e047c286e11ea93b5e4a18f688d6b1ad4166c72f059909c602c82709d9b4eec77545498c021522761c421239d30260e28c089d2f0d541cf87b69cc34a4c7308a6a9d23143479d4e61986649226f2c18909bd309e2fb821b0bd930161d79210971f17d430181129307180c4c14b4784ce4b82144c25b0cba0a2258bc11b0c820fcc2f64a6f80e2022c6254a2387520d1e2fa923484e306f41a34241848209c24fed13703fd273e28c8548832b0d040ca457d81ae273a2bbc6ef13c103d607a80f70aed15ee07882ec8aef15dc2be86928aeb15d42bd49df8de21a1c2f3428b84b6334405a828b07f244b24e7c25b22e9272632e8416937703c4537499f80aa033c05a499982d2091438a497f869a42aa1a3c3472575159e2b392fc8e8f18043a349498106058a4a1cf5f070e3de2275ca23244e12242418a6489cb13ac2728ff49253423c66648f193de040455f48eb8b86199a467c4cf2431228e24b8e72913f1a547304895971211e45c7486584fa219434a88f091171a5443bc2d91ce9219613f806290bb1924726484d9e9a3c541048efe8fd30bc40c082ea8f7b27f40808b168f1345bc105475d84123c3a386cee504123b9a1bcc1d10205083626e83790169082e6f2820d0416083477e46f981a21d72106cde5041a0824789420b84163be2369cc3309c1190e1ca907a8c2f17f498c45ef8c7e0cf2263c07700ea478a1f0c41b08ce10da0d6c5ff0bdd001600281ad00e201cc263815b07c1131e0d6801b0016131a1f0c86525f22172002c3e1000917be1b283ce898f4c0c08441ad800a06b41f0c3e1129216cc45343e1800a16bc2d68894835b028c04c9315035a06a497c80751872469c08983090d1e23b444f43c380e201d48fe4379814e028c03b807318090cee35986d0800b0014053801f06f90bce2fb91f080271a2c347857e800b04bc2c58005014e0294051801301322ab41794005800a45dc03a80730b160de48d3830905e20c9419d868b0da627521bcc929133e162c4544005a2ee00148d3837907860c242c58b47119d0f0e1e191a7014a028c03a80730b160c8c178833b0d1627543698327260621da1e1c0a5003a162c0fe82f380ea01cc17982f0867702940028fff014e190c00e8205209e154c19d437980e201d4300823a85e71a2c1f04005a2ee0012124c07500e60c641794005800a04be03a80732401001638680050146006c005801d04920cec2a988eb109a04bc45181e31286047c1048ebe86770294053807500e60cec32186f9113d0cee052801d040a01dc78d807300ea222c792854f13921be42f74249814a0074102807700ea1b7426382491e223c6c4458f2507b60cec2a7824d0c2e26ec4e487e924161e244e785a306f1092636e80a300ee006c03a8553137623ac4a1812f0f7a213408f8ec31d9a3b5c12483db0676173430b83c3255d250e2a9897e898f131c2a989bb12861ef62d588a2898f029400e82050146006c263812f1d81131e052801d040a1b7426389991e41131e0398ed902da01dc78d833b07b6115c24e84c70f7a1e4c1d0499f8d1630e244fc0a7014a01dc03a931e91173c442e68f248e1b01d4039870d00ea01cc37c91a7014a00742c585851d2230e237cc68f05e100d635b851f1d2d00162c5889f000a222c37c86b7006a266637791a68df3222c37c8c69014e028c27046f980ea01cc37c488b80e63b7c03b8998806b01d479480771eca3dbc2bf85cd0a3e277a002c071014a02640058075003a162c002892103c63c0c01a91ff046d00d6613888b041a3cca002c54d014a00740fe8f19001640fc03a8f29041200d48b28004806b01d401a8f28913f411c44f85930b22225244fc0a500160074822889e933312c44cc899ea09f3dbc2a88f18a08f228c052800b003a41160ff8f19041240fe0f18f0286d317fc1b4413d827a0a8281ec5ff0a8540be2fe8d089b5f1adc6d7494187a20f341aa839f12814086013814f235d404e1d384c90959400e30182750f4210cc1d383cc9fff01d403b91e684a318041b582509ffb1a5c4c94ff18752179a6dec6970d2a171a627cdbd189d3fa633285c697431a5c34c8d9f03aa2e827f1c14b1cb13f6e3c581129a6b1e8469a4815853e20527eac1a30a013f4610d92728a5f452c2974fcf810e08fa623c6810db2311a41acd61106a34ea7e1c10116393e563128d269f27189433449458a161a7c04b493f928a24fc5434f8b8d760b4a6dfcdbf13a53dfe2fb851f0bd11ab635693729eeb236422c86689ee740cc7ee82a9208d3ce628986070b2a4a2a68ec17d02ee347265ec30926de1ebc65e91149e6b0ba439090ac997b32f48864f2f810608fa795c2690ff13bce13186109d3b0c241974e958d26162489b8e949d2f18ac2bf4e9584c63a4616281fc9d17098c15c86109d0f18ac22d4e418c02151271ac0cd035118e688a86391b95388e1b284449b2318842da85f91b22199a650c3f9194138861d787189c3b0fe41f892349867060c619455d8b2e15726f2d3a31e19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214a02dc05b107502ae289855c81531d6c326409b8fe202ac1dc80a901361fac00a800905ba043c8e081a30e9d02ae91c80a90136015c02a80150012138c24b82dd021e3b1a054ce2b0cf9026e0719239100e005c05680a923ca026c27081170e9d026e34c874f0fd602ac04d81a30a061b6c19986030cc5479618187ea900f201c24087eb09261d3c8f281a3002d479602b8055002a0024087877ca3c712d47ea51d99396077a072c1ed0b3203928e6c11f2399474e4d58112a39f09a461d51cd80ae015476844578fd6002402b80551d8e00548e68ecc80b7201c00189310fd6026c02d805700aa0054004810f002e470476381010346475c22b51cd834604228e3c69724ed281676082071d7d04d67738a05026a27941038ec08e1b1c3477b40e181c212640a14fbf8c02486a7ccc46d0aa93ca60478f2888af3e647dc84571f7d470e22188b4a383015c02a8c3f247146be35986d4a34316843518d88859f067c16751918bee212c952518d884a424a650c309234e32822c2c585231a386c2d58d76a31b167c2c98d6e8b0b2e645e6859117a9004e347868b0d2216149918012a317162c7b481ee8ab74bbc2ad4f759eea07b4791451d840206f628e81bd0a89420e18c8f80a10307542d49014909301cc424473b8d321e3c74141f5819a0cd20f7c1ef035607d46b685b3179507be0f78d810e762f6a0f7c1ef03ea16945cc50778bfe4fb2321c38b0c851e0e83b9081070e420a392c7250f060d728c2c60717b1460e349842d885a10ac013518188f22e928bdc4b309c145e6283817d09fd42f622090bca2ef1bd42808b9f09fd3fae18c8e8d1fd61bca79dc79f1e753ce634f8f389fdb309c1f988ee9f9b01040f1437984d20de27e5c4150cd505b67e5816502da3f327e5cfed1f9545d610d91d2917b01c411b88bc8dbf01d436f4e07813a02c420b4b87970e381a8b6c4b9096e35528b3d0ed25464a6a8b2c30905d5456674092592439455e8d682d2a2a7062c943514f86662aea2acd0650ab240ca58dc4cb26a5280658d8a0093f3035c20b49c993f227228a6c40f0cde0f340648042a2971a2c347858080870f3402183c8a2931ae426586f4868f0ebc1a35141869a1622711ce230d1a078289dc5c507b901362d1804c88ef11ec23b89f4a27311e488d51378c5648d274fc69f0b3a1b0a68cc1351d3d1fb63f68b1e8223008c008811097032e042d485b319d12e0668c8b809f873f0c501512ba12e4b9269bc40f0cdd049e0788126973f035469b4297901e2e7a077c29701dd38b63538e2c880f0f6420348378be220da014c52b0051006629580189e7f3cfc87443db87b64e323eec0d70fb9089e11391c68513035c1444ddb8bf6376a47cc27d11f111361f9844c81b717c406d4c65803e31925f3c5fd17cd44962f9920c9bb317c46ec426f80d209ba68fc31b1a3d191e35386469e7f4ddc79f4bab82662eaa632c00b18c931262f88c48817b175c05e4e1789aa385a541c5a7150544861a0834b0891355e6a38d5f0976355a77cc4ab1df1447e0229124808f04240868047138d3b5e25590c492873b5c4a1838d07123d7276bced71eb20e4c7b3511984c6080a474c8e90d8d444e13483fb0ca10b4625d82d0973f427c08944a98d221a2484c84a921b50ba630182e9173e451a887c5bb12411886310845a8aab462c2aa51058bfa09f48668be6a1f7272c2e150f580c24dc422550f18c161f244f950eb8916111a86ac48b0252039c07984469c631cbc72c4e2fa4c6128a715c6032435362696586c29a730fe431f488f883a446c25080fb111d223644683349a6f0fb45a34c158cca0cd2532d0a70959294e2658dca94a316dc49049f993f2389c3068e2a93f318243058e24939338a471886071c5d1f761f689c88bdb18244fc934a84c317b42f382610c81175e3ee84710bad1f763ee8475090234da3eeca5108ce294a3c6c78d25c634e453284731b111da6221907a886f2d549ce84368ecf07143b1c20304c60baa21bcbf521aa306487887690f4a1d8c3d487670fba1f448758be101f610dc60b89e9182643d460a90f78b324dd287ac5ff12c910de1ee8c1303aa14fc3968677182a287c35990fb0da2307423084371816341c6088c0d097643da86ad0f10ece1f4434a858b21ea43540ea9313101e305a87dc3090c56445287ac58b183243c43b387dd21d62f8460a85c126ea305c2f98d08a1e343ac5f0829101f60a840ea9295182543ae5fa86b585aa0a4c18186b51cb1439629d85c0a1bb074470950d58b6e304a650c309139f328484c47878be6273a3a5c74b04210d6e017835b0f0e01f2338c5090ce24c742f450d1980a1a3447a50cd83be078c2fe91aaa18347748f150a38b4616846c2509b82be1bbc0c483f92113052c27046578cae1b6a46cc56b11b141fe35b84cf0c6a1bc2650c331065e3284379507b808e3aac1b6434d869a0df21b4c021004a0da41b650758c124e62834c61b08b5415e35b86f4a0a701140208160a09f03a40a85047973616a46b84bc9979216342cb8b9097932e4c2d18bc8a08b13340a3503f8bea4f927ffc67f213d36362dc8d8c9feb149c6024ee98b424272773cee51dd2081c77340b9805e02e496181429f134a342a34f258bee086c11e475d9f121d747924f8586124dba7c0c61b0de503be72c92730606) (ReplayFast.packedGroup 6 0x2f488a87af01de3e143588f8108ee2af418491a70f5e3e14358871f0bfa49c40be916b23922f9c43491048bbb134463d8c7519a111de18491a71b9e06649388c5681df03bc2ee8afa81df226c18480bd234e32f407785dd160621c458482d5160211dc374829115a91ba63d88aa48bbb03bc5c7889a81df226c18480bd0f5e44547c286b10d2a469c02d84d101de347c05a81a506661e846738ccf0bba3422077c89b061202f43d784d1234e3e143588ca322fe34d405a81df019210dc62d40bd91360c240778d3b1a8602f48748d3d128a2e2205ec0bd01de34ec5c98afa81df226c39d830921d21ba468e80ef22191ba644d873b0dd2296418490e9234e03bc74e910d219e4232077c30905ba1ae41499273225a03bc977915698f70a0463d46e991361cec374830921d2296472582dc8dd30c248d38e9d221a0a0413c819d19a21ba405a4e4b80b61ae472c912d01de13440a84a59861243a452c890104fa044c2e18f81121e47443458ef921b5240618491a70666410c48081990062334437949018612469c19990430332334448093050dee1a1c1f588371fb5296618491a703460ccc13c8a5898f7423466886e892030c2485f90988e77226c4808b8f0612469c39d8e9d221a273c069868b0352436c0a68c7a8e77226c4808b8f092e0c242e381ef05ba1cec63d86b90526116c254909f21591e46254879109592e3e1848297171e1a1433f82eb0ee642643798003033e410c06b8085226241ec0b14901817a240444d805b172631ea673c72102a20a6c8564c7b96162bf457f89f50d423c9a5c9cdc10b8e07bc2498e8294b3124c4accfd50746134488049019136016c6b78d4b1ab21a847938a5880b7132c02d489b99c2240444d90ef15c924065728e4b113633c44ac85fb19ce0a5c3428ce30ee6106c4808bf5172631ea36fc1131575000e00186de9093000c42451838006460a650c003194145de0019176a23f000c88f4cbd800632f25cfc003173d38be0018e2e939f000c4e742e980060ba2860c00321813e260018f889e23000c788436980060da28f6c00326b936360018d8ca207000c8814f6580063d92537c00314dd455600191548e0f000c383457d800615f2145c00305152d1e0018b46a007000c8014d35800634d253bc00314ed40860019020a3cb000c946420d800608324bdc00312f531ce0018c729b23000c6c8486b800621aa7cac0031f29371e0018dc69b9b000c6e6435380060d4a556c00315591e8600187a09a4f000c693463b800618ea668c00319a1206e001881a9897000c6254a79800629e23bfc0030efd073e00181ce835f000c0d74433800610ca146c00305190a5600182949b9f000c6e747cf80061f3a8a3c003228d477600192dca39b000c95f51cb80064b3a1e9c00307a546fe00191bea393000c91f51c1800649ea8dcc00324fd46de0019246a2d7000c8e45135800647d238dc0030e35440600191caa11b000c88040b5800602d2013c003004d3a3e001908c92031ae418c8bbb022e3a3c37947d98fc21f6244dce4b19d22b94480889aa1fb108c4d580189137000c89a91f711361a1433f868100521dcc38f88cf1f02036c05a82e721f944d600184cb0062385c0d74e4b9c963382877c695052d392e6748e4b15ca3e7e34a8dc09e57052c7674ee58aba23ba2aac4b70aa9392e5728ce31c9633a43c78cf108362e3c3508cef0b421b046738b9317e9392e7258ae49d27132c94d4e4b800633a46e086850cfe30e43b985cb0866124c1d1c0030745370684f880f0051322e8638588980b17d41d790ef21d90586001808f24ca25a43db863b02c12e4e0478e9296ff07542c993d093cb000c904861b0bf619fc34088651f021bc406d88370cd6062412f91b893bf023c3db8161073e3e7a4ddc0910022431244dc40f0bf6427c047898310ca226c978916a847b180c047823c936b1c04795864e934f33bc2d08cf085070a0c064815e9277119c36049318b86026a496c5a90b1e2e4a487c0030be2186c333809b2412277c2f391f90d0e3e0246bc5c12711224e35b89a690a7000c47a814f25360ebc2f882e7218217ac8fa8413010302041e6483b84362dfc6134121824229aa403c80705ce23d226fc3f909bd201e2fa83af180a17ac28f91b68fe34a6c34687c08fd7052c17745dda22a177417747c1875e301417384b08bc3132c3468687095a17841dc474f8c3617c494183b88cfb1ac424584568abb000c8ee436786ce111222bc00309964c448bb83b8885b18ac08e43b989961bc208ccef90bcd038e18d86330de5026e2f8811880b726d484c40598996140202bc0030e2e4a4c10c842c80ab18ac9a9401786be111200ac0e7025100264dd8128800748e43f5801700b2015c02a801500120ee408481a30aba4f5c001845700b5000e00b87eb0012005404d83b90212038c0d180031c96015c02a87c1112624ec0ea866393ca3b922aec7eb0136016c071800305aa015c02a8931226a235a1dcc0031262038c02d80030fd6026c16a83b9239a235a1dcc05b27aa0ee422bc0030fd6026c16a938a8773000c3f5809b05aa392c02b80550f82224c46b893b023e243a071c05b00061fac04d82d5002e0054004848b107624b46e088d7021e040408f8c8a80b7016c91c8457002d016e00180170136122c02d40ad8b1a)) (q (ReplayFast.packedGroup 6 0x145c1b58c1083f7145c35d8fc506fa07ec2f7433d87d20fb419e44cd899a140a2a5c00d06d6152c2c58c630d2e00142a1868d0d0e261a62cc4931d8d2e461c78eb2970f062426e4a83a5de3baa12bc257047129ce26b8ec7127e41724edc2f5064a370c4ed454b800a162c2a5854513770dac8f2492da2e24dc42a5489ba77e00142c58a3b1ed22e7c76f483da5ce0cba41ac413081602d232ec9cb0619188e7e281f91821121e35c8e8d032218ba190c6b90642226a236c48708da29ca186c30d07dd13ae5c38de087df2a0c4968a831d3a2e42186c83d1702162c186840f24e6396418182930d763da4607819109d50c363118b810d7620f42c583031cb2324432e830d021a044c0a283ee861b00142c58a3b24e20c347ca465d9ed2303c089810c861b0c3493881990219188e41e8b810c421afc64885fb0c46103c205841314ea20d424b8063137602bc18682931cb230cc42483330cba3b624ddc0050b1642347c980b48c4720f42fd8b81000a162c7b48c0f1b6619bc33382810c4602d462c819d0a06060c26683a502ba17ec4dd914c87df00142c585f107de1864846866898b3162c41e8b81181e3da462c858b107a2e047b482930606492c5638ceb8b4e16a45aa4c5985260c0c0898c5899cb02749904c91914a20f263bc2930606316672c92731c663c6a61dc699084a1a4a60ec367004d304634c8e8f14ed303e2f886190ccd302e954881e862b0c5418b80b4980b1b643374bcf8bf645325d1c6bb1f8a3164213834108890b3614982cc8a43160c2c083f50a412c3611c8fcd0475269e4d38b0d0b52352c2338d3a961b2e2c2338b88960b103405a4a75a08e16cc2d38bce912b17ec6f348358d7e269c41a85a91129269e2d985a708fa2e8a4c3d11f089123ee68585a719c50ffe4c383fe907f44b41fc845a907b1afc0f7467586060cc2166c2cd05d918d614984eb05d918be1498ecf063213ae39782d285ef0fe469a41cd8c6e18d405a4161861a02d2054c1ef039a0bdc0b080a9183213ac55e81130032118417944eb817a05847ed81cd05ee02a465e8abd10261f1c405883d182213ac60586750c5e25f241ec49305e519d634e8a1f18163c9c607462f86aa30121bcc2f50ce10bce0d1869d20f6141c17a83fb239e45fa0e6c1cd1612058417b80bd1fb620440e682f30c0626d458342f385ee073405e81611fb6204438080a906f22c1410d92b30bee047417986050c5a18bc8f98adf039e0eb413482eb05d20bba1bcc8110e02202c3e6860b0e5a0de456f41cd82c20bdc34e8675039a1a6436d85f706df35ec2868231812e2e5a0e6c1cd14ea19d434c86db0bee08c20e6c0a906de073411885c705ba1c5e24a905e846319d434c80a902c20bdc0d186db0e86171c5ca82dd210208c48b1436f8cea1a640b080bd0b7a21d41b7811b05ba419233ac0bd02c23f6c40582f7015219d46a08ceb1a821f843e6897d06aa1edc301808f073e1c5c6ba81cd1af64c4c92181d11ea11c5e709883d03a23c946bd4675817a05847ed88110e02202c17b80a90cea1e3c054816105ee02f47ed880b10221c0433a85c7092e0b7482f41cd85e6073233ac69d261a068c3a1867522fe09a456f8c3b0c160fec2838461107e073438b8d3e907f34f438bce3f12f919d698682f5060e0c147a984b50866194a296c64d08730914061883e85ef07bc17b41cd8bee086c08e817103990bde0b080a9017a3f6c6b68809212e2044380869d1606304c17b8d6b0c12274c32782f504d245fc6b08e2d1a950bde49e85f7043605c417b8d6905f304740e6c62d0c5e073c0e680b485ef202484b88110e0227cc7fd84b507f61c5c32990ad1ab1058605e8d711fd6360c6488fdb10161f343518b0d05ee35e48828c1d0cea429496a931301f614241aa8d7f11de18bc0b042f78a1614fc5cd40a995ca33a44d3843919d233cc63b86a319de23fc47d8bf50a5a0be417b80a919ca33b2054d18910221c0440587cd0c1239744f480a9234133962fb921a887333a46798c770872269c6724ceb88ce3542672c14b0d46462440587e119de2fd429682f502420bbc1cf82130436490c676452da312202484b909d109e274c3028ceb023a33b221cc9a70d46462440587b519de3394670841d052210e43ff8bf506aa14b48518674a2271db493c4cf3817a33ca69bc5fb1a6d3f664b98fd8a21b103c283510583aa2e6a6a4cd57097212fc6a450bf811e057a856c4b91ac126d630489b4980b43b48b38c050d1a0fb481f4e2f83464c347178fd4a14703ec4ef507ba3c63d4a7f5c0bd1ae2428c6c14fdb8d8646243518c909f0b18b431780b487df18b49b683ef2469322e64592349f030a4c0c182ec9e6b0c2435c912d1e6a116a08cc61b0be23e048e8868b0d0e04641764f558502445a79acf3524e53be61f3869923a5155623685549d3b16746b44b018e9e132c8a940bd817a2c0434c909f1579392e6c786f28fbf1f2c3ef93989b9f1adc6504cbd8bea486a01ac62b006903e607c8f55004d00d60ac837d0069315e0bc812c9727028405881a6971f05143d047eb833e066485d80030fd52c0605e8699213e37046094ad58d723faa52cc4d10c7a1bda44dc4d10de91cee88989688e3f1ac48bb8dca8dd31a34348914088ef028c05780b1030205ec8f680ef878a057a05ec89b0612) (ReplayFast.packedGroup 6 0x75447e4107a52a07ec08389490d461b0440587cd149125260fd8949020e1afc16f8ae9023e171c7ee89371e9929265248a08949b018c01b80612709252608381fb0d461b0440587cd0d7e0b7c5ee85c71e9a018c03080cd1291292652489e914992396100800f21b11c0e4728ae6820f272c3814105820e04148f24bd38d2e0a5a5c6c49720bd1c0e0fd86a30d82202c3e6870315de2e34989470383f61a8c360880b0f9a2f745e9870307ce33ea5e9c6a30d82202c3e68bdd0fc214345e94bdd97fe079c989473b8e763ca2469cc7f19063a0430391591022084c380933304711c0e0fd86a30d82202c3f0879f0eca2924577829102020a8438181d111760d5433b834e8af704ac95688d30af5254e09692ad11b6254a5e9d31326962cce0e88355069d276e9888b32917b17ec7aa4317862e3e02054c6bf0151015e99780568b0b01d445e43ef87de161248ac6a512290da600e83688a371a2c4ed44418882342a1a2c34521790b1e05e8d7084af146c12b4127858e049a5bec4272151206e8d3881a8e8f24243a34353a34e0d4a4ccc0af1a3d1f262d287c8922b16948784369801e0da205fc0bf1331092e8d390208377092c0dd46aba34e3732055c6ab01551ede00c8bfe869f08f41a787b68ce72df43398914948b2914240847d14852916522848919c12c9658c83e1164911c624484708dd31a243744a478f1e417a4edc69113b6237a238c471148d2e8e18e831b23952e5e18e8c3320ad2e261848e4a8a2b068c28a8c5a93bf0d544ef47718ee2274a5c0c5cb1a692db63048e2c9667132c83f93530c6e47b24ecc9d924be26fa0bcc12d11a605e41984b2d9bba10846fd4a758d6e115a533c30920ad011e074804694bb168457a494d8d221a2c308914a89d725342754a57829a29042588691186529060a684b2942b062c25840138d0a004a2eec6ef0bb90ce634f8338920304045204361833a1332048c01101210ce635086a3194d09c613e890083f707ec19c81fb13960fba0fdc1fb04e20d8434c80f30d7e108c4c980a894170b74650427186c203cc0fd86bf141602a42c582709417272c1b08ceb1825276e2659110934f0b74251436186c216b42d385b303f6162c1388bca91f71adc18490e100b64264379818319cd09c628b82709137295c7a34625837a07721b0c8a503f70d8428b86251136269c47d83610a2e189444d858b134e39040e880f313b616bc5b686a303f6282a4edc5171c82074464686a303f629724d3c5b30b5a2e942c58e4103a203cc5ba86a303f6285247dcd410b5e2e2244dc6251136438c60c489b8c4a16cc2d68b648e070a7c38148138cce484c2c1462593960d8635f81ef14ce1afc0f789a706c223ec5c08a75224e204c3e3858b1ed20fec51d8625113617f400289db24e2063469384f5033a066459948fb8b52169c5c48b2d01e6169c2d48b6d0b4e23ec676841b1d212cb61b0889b01e6466a1b0cceb06c2304a533c0050b1617ec79f4987891211f4533465d8346044a1b0c5b30b4e2d7a073c0e72359095e1b0903c83f34bbc12b40f381e60c6432e81f9067117be35c915722590c363d08c7483f30c342f780f3130e145c35c86970b1640f42a581f9213e07724c3c30d01e6162c0ed8049224a36649338e8c8c47010402281628bdf197464883388a97145c9c183411f89123635c8e4b0de60994169431f863e18a43cb433d86c617ba138c365207907ee080848108cd04960898ac881e7197419c80f3061a1a5c002858b0a2e04942f99125165a318c2a5843d14ed0496186865d01e6123430086bb0b16188c13881fb227e15048b88bed08c20cf44c38419084a04942d785b31831049609285ad16a904965cb8bdd176a2ef48698124891b0c3428b86bb000a162c6318543091a3f12596c517000a162c2f9912518c62e8c246c1f90bdd09c630085170b16188c5d1854122e6112a092c4bf024903ce32e833901e60c3413886010b6616bc32e8c1884e30c342c585170cba03cc2d985af1a8229746c1848102021a7413840f38cba03cc19c44678d8a202c3cf8765165a0a82138c6c510161e7c2a18355087507665d28467176903ce648830d03b2197435f80f305c209c43008cef034631548d2927284e34a4418640f38cba3244186851703b2162c07985430c0233bc5f68bd3258a128c0d1848d18b503ce32e8c11192245c418685170d2e1afc079834515d903ce0028049052a1aec2c58a771a1634f413880f318b134f635d8fc49a1703b445a4cef96ca16b45524c11a456282a5e9cc110b5a2e120ecc65d03b20ce25e2d181178929ce057809d050d123618591b10669095e12b81fe8673123435f8339172e16746ba448d8b6616b42cd8bd283b30c3428b80050b1633bc30081d90a86123463185ee891b0c342c5851719de18042a183610d7e12343c7858b061a33bc300892d0a2e39040ed81d90d761a5c0028027052a29dc44c918301e603dc5398e5905c133be35f8495061a145c35d80050b1633bc311913f1f8a07e48b985ef0895188e28b86bb000a162c8d4836b06c6188a677c65d0d7e0c3428b86bb0b1632448b88bed227e4b147e281f903ba012489281fb032202c40948cef24e60b82677c6bf0322125476392731439261e34b8005130d3246186858b20ed30465bc85af19dd07ee89f81fa8bdf))) (q (q (ReplayFast.packedGroup 6 0x304459b88a5163211e49a08b06982306cc240918910161e7c20790a10f16181415284b503163cb44528ddb095a118458c8355232a2caa0d9cc1123122044380880b0fc21f34696850d26262b3430492eb1c32193406189e9036534b62408aca9a3f181408e4d1585ba3b7a608c52b114a3042174c3af184e20ec34682e8890317d490d931b101e1a04342848116b7086c9368fed2566073a4d4d03f253618144d4437984360de24ffd25d22561f2a4acc5f111da07145ad409b8b16026c0fd48938612224a1b0c6db06c2140c34284c92395205627d8332835b0d940d645258a4a27fa00bc427002d1fae1fc87ea81f32df407c458f8b1e2052186c0990619214e0898acc8bdf0c3c2f748079e6a39623f8d30d12b10ba642988070fe10b4635382d080e701cc17440b982ca02e2608c481158d243e0018e8c814b002c052471ba5061bca189c2dd0f9d026e487809b0c3617c413c82810cce455418986f323a21a2c38d90da8e4320fc896845b0d720c3c7e8812f24e60a4c72c8317042e1c843d08c111b1e08fc36c85750c69343618680b49a17086c6f486788c4f23e43138be699df1afc2e146278612085c9388d1d2392189c5c1878a99cf42343354ce1a1ce1aaa081c5f702063c94450807101122e3c0e78fed0d1e15740a492a493374c34809899a97c745fc5f19162877b1a7455a83bd16892dbe90d830316de49ca5c7c21b10760bbc48d83f3171d32a61cd8b5f0b5e3172240d1891016120455f934115792d865af858f16c101ee35f807a994f0b741974c9185ba221a447c7b50f3e3d4c617888f189932361018263065d322e1338332990742340e7832e859b0c6416643a38d72420a0d7c1af236e0e8a3cbc3190f2e37ac7254c81892a271a2adc6b90632156c7464c7f96d63c0a082c68d020a112263ec30f225a13e41994c79a1ce49ca394c9e10a050b2639491ad059131d60fb85e898d31a1c35b85c51c8129e61108a7898c71a2c651484385ba210a62cc30902311d960ce876483eb07d40314c1186120ccc8678d1d239112064f78481157d302626880b498074bbc95c4c019802467a5efd0e7064a0baa5eecf0b04123c82227c37b017902960518099014a029c9ab90af089d2f1e7e580b4926346fc498444f8416113a5c1c3ed07d61bda5b7c22922fd226e44d8f5696d73c641038f3296b7186c35b851f19151f7e3ef9312939b34bc4e690928c6318cc31880b496671164199424d8bfa0932590c5f125e10c461888d98911b063444641eb83d62c3c2108b10952b4ce43ec90f683d7107420d8b20837b17cc10081eb0379267e8a1899e94b302bc058831314b1292e21983cc949336dc31e46518ca202f2523c3f30de113560bd86f4828f13540a343cf803e0db41e743b1948e131a013c02707624302130c3f904c1291e3468c688f830d5422445e18996178474987c110b52916697904f139b02bc11187e8830b4ab44e6818505d9266e82280b492930bac3f4832291a717d44a442058166081243ec6db09ee0edc2564783952e2a643048a9c8bb3234c75c45278a4e1762321c473209517662ae85d900ea21f2320c14b08560ec425945e38166266a2ecc11b0aba178c2ec80a50c810e463218391148a41cc1c6906c8c871e0c321906f071e41aa522c393071241f2517ca99152a36d45474a0fa32e37b22e8c1cb1b721742320c52510fa432c32049ff875a48424d6cb5b095d1d1e3a38396910f171c0f78886923b450c4fc46518b7a1942443c497148d1d1e3a3836c873312747bb4397935a24741cb83991eb91efe3df88871d31277e75182071d4926b648e8f6307263df24a4c3c906920dea242c02306d9120e2428a170906283a242c489090a2f1a23bc18908ed24767af8f79072a3e0a46ccb670b56317a469cca91da922ee30c8dd9181223b244dced505523c8a41ed0c725b21c8a0f5c1c511b207aa3fbc7f71079119e12c8286835b11140d68e8e86e30dc423347498e923d222a8cf1907123c5a2a7c54f0aa2154c828454fa052153c81a45e9962e17a243ec5e90bd601dc2ae47fba31e4af419947759e3e4dec7844765834a33423a9d3af1e391d1e1a082a68adb15b41a646fb813e02bc0d446c19e0a3c3c2e68efa8d5b35246ab916d1acd143e99d931286e30dc428746779e8e3d341ca8f408ca3226c7a6451196de047c5ce450f935a360a26dc7fb0ca111d612d863c88e3433c4ff446790fa35fa22fc7530d8510ee18c91488787446c8ca80fb13bd0bfe286896116664c4a158d11310110a86289860d0d5909361e191bf1e5e02d2083d25f0396490c126929e812302441e540ff86ca4a9a07ec0fd01fe287207ec0fd091211d460680ff81fa291407e869908463efc23880a881fb041c64081071496041c601810701fa3ff469140fd820e0a84696891f123a2e0c0fd86a30d8220243d4876d10161e7c3b287cd052214fc0ea8dbb0cee143c288867b06aa22ec07d80ff01fa33fc37d8449254e1dd43488d1509b6343415882af08be3b0c127817505fd0a8608382a11396348a150c10703f61a8c3608b8310161d9414881d5054204041f38cfe820f041c517843b020e2f7a21dc10703f629244a48c7d0c021b1c405879f0d7e3efc63c81011e76119c21d81d106aa234c3a393ec9493041c0fd8949139631f24a4cb6b0a1a) (ReplayFast.packedGroup 6 0x1a1484f407b803203f400381ab00f6023c8ba8865084501ee0d5801901fa1afc295807b0b1622ec1f7407b800e006403d888b1b8101ee00386bf003206ac046840f1df20b7c03d840f22be2294451408d8356006407e852b011a162c2d48c0f16c102360d5801901fa17d400386bf0a56023498a82d903be1b6c3428681113e312406d8185129239540e28e6b01c639c4154811999b22d42071c5e3064630cc8f640db8bea1b6c3408c490d0a4a0c90d93150ee6124c0d7408d80321afc00380fd0356036c2fa852b05b2038c2e188ed0c321af40ac808d00f634c414e408d8c320564476822101b631942fa8119011a29bc24b90f926e23d2208cc61914d24b0433540e38a56077c35f801905b2001c07e81ab01b631940f59015189e038c0468351171902362fa8d3106be0232071d0590bc629a45c392c120c619b42748b471ff1036e2fa8b2123ee4a0c08c8681242e036c07182e705050d7e2fa835f075a0f2214ecc65228e29e44a441ab803203f42fa86bf0a56171c0d5888b0db5022e045886883a7023c93281d302bd09867c28a2284bf09842f341eb853a1a3412f40958bea429c14e4019800e00640fd809503461afc0f580190b4e14ac0544095803207ec2d380050b1614ac04a801903f61afc1cd88a513560b7424b878f1ce50e962fa928319410e6e1cd801887430df485583f50ca5006600c86991b82001a1b0cf11148d0d5e30192fb06734a0c84f868505ef0c243b985cb21320bdc379421587ea0fdc37b41d381d222d20dfc4970e8d0066003821503a6006419493371e52427c17381bf20a648da00cc21500321afc29582dd1dbe221a189cb8f22e90bce75588b51501074e00382150d7e00640e9808f02be09f493882e7266d085610a80190226001a10ac6bf003208540e9429d875e29aa12fc3af207e388452b84de842b17d400386bf21e6131c0f58199033e0b747b28ff1190507ae2fa90f3098e07ac183821501420c4a10ac307098e17d40e78f651fe107ae4d58685194e0bb414081450bea43cc2638f651fe2440a00cc0070032085404786031ffe041c0f584f704be12041d24215800e00a498685f5101e19fc0f584d1042a0214208913118b6145445a4215861218c438d41eba61a194c9b1840918e500660f586bf0a56085400c425f8346023c0af81830c064c3480184ab266e45fc12f8a4a842b171c10a909e803307ac003852b00321184054847d18560bcc6174019800e00640f586bf0a56203c2e3821585ba39d20f5c007261a068c2fd840f221a37cc2308215053a1b1c0f5880a853b361c26785dd19cd0856047927121361e2a0f5c0190346443423085fb21e637cc2078c49096a068c35f82dd17c6128c14082f506c2223a083c10704ea1fc20ebc0251231074e2958c90836705c40e7410783463ea2049c631123502360498c4a80e7086c0b8400780e6041c0038a5c80e7001c07e8073157610b404690dd15e102362fa821b1e4a0234043852500e2451c35587e9174618c41d485ea80e7001c07e810703662be435186c310221c0455d8af5043614940e98ee90c9e0bd4134926d00e60bba0e9cabb0c0a182c08e8af08367001c5694107800e03f435f852b020e06cc904821b1a163dbc905831d075224c20d9c00701fa041c10d8423188e1a144a44107800e2aea049c2210d55001e00381fb0b4e00142c5852b01260256054827d1ed228ec20584130c3e073c10d881a812733ac003c0930c06486c003409381261a843518be48127024c04a80070a1a1afc3618961214a202c1aa829d0ffe32045608421158502560038699213e025400386990126172445288fb00b6438419c8a59209e46343e08960812b06cc5684007812607ac003850d15ae1a8c04b8aa6800f14341de86a305221b0c8528961101620240eb81d306ae1f843ff876d24be107420f8925000e041c3aa8795074202541ef82150ba50ef62868ad908f2129447e41eb877a0c2402d91a70b1e0ef402d80930a1a0d443638e4f157207ac405829d0d461ffa2c7cfff2132266426884cf1a190ef60d986bf15a2180c36d810d0fda0ef2252c1d51541024e04986032436024c24081b30e7a2d242528b3716322b745a284790d461b1c40588110f3e1c042c7830914ce1adc25a86f3198e18140c6865f0c9d12960d9873d16920c2487484a510161e7c2c7cb410b1e2c9239ec60303663ffc36d87f90d0a1a8c361880b16921ed484c805b21b612d459581eb2081129663786c68903180c98d86db0d0a1a045ad4093812632f45654093836612040498ad1159617d455f8ac508f21b1c474880b06aa1e7c3da873d1586107489c84a50b1e0e7c89b8ac88e7b0c248d38e170f2243b43d5880f09a6032c342867f0b9602d2049c1b315a20c248d38acb101e19fc34285f50612436c8b285cb21321bcc0c1873d0bca10cc0d28a4b0792024c199448189022b2c0d98c5915a1120656593150366120456847f9886a336a240c40f09022c840ce832918f512066f9840f0c362c846c384cf117a09e405a43bd85ba394a0d9c8332312202c3e6931303a206cc4088603136a12041de860325f209f447c8be70ff2085c04386050f1628ec205915f039e1a14938884905d92ace10b80b4906712040d98c11168a1a742958e2b01522c6441981d51565304624091891016)) (q (ReplayFast.packedGroup 6 0xa4c61c8e59060608840a282610c3a3d94846904284c3093c2f890f30bcd08861108681101d08869398293049e17c410f8c391cb20c0c2f3861d0442053484680b5066603541b74221849e3764127830324e63964149822109ca38cc169867f23ed097e4e5824fa38e0dc407982611fa21ad42df81df049e399c407424f8d6a09842df880f06e203cc939822105260984272821f18723f4472c8303054619fc73b8e6d055a0b4c127825f0eee1d140f88e4d133e39ba12fc0f3060639dc34086830bea49cc10f8e5905460bec17e817502d21b744d48e851cbe38cc12f819f1e210dc61308fd10d6a203c34b8b350b7e077c1da8e6683bb188c0ee4261a4e6087c1498c391fa239641818261101e1b6491a82ad0c5a3e141bc837106650de611380d707990986939821f052630e47e88e5906060de4156826101690ed66b18c5e86f349cc74385df06f2087c7e880a1013a49cc22682931872396418186db0d321a5c21c8151076a13740d28433090a0ccc11383d088730524821819f044e035c0b188b507a10ed634b81df0d32027482783b51cd239947318e510dc21fb21dac69702750de61d792751cb2053435d82930a3e49cc10f8c39060612b434986d9246a38741b88333044e44041e643718db2371c1b7d1c907990ac61058a9e855b29cc46242a185ce057a0e1c2a11b024a540e180a885432c2494a8f9f1ad908c636a86b30b81083e28b85b70d663f1430a80b304ca0df46b941e986e21d720e1c1c31ada02f46c18c190bee03cc34e86c31012425c11883791881070e05e8d830d3a0dbc6b64049981a01247fe8d4a81eb03f47588f3880af0a4c60186348093012429580bd1aaa353428580571a9e2e2c0ea85930a621f2c3eb82a1190e0a4c1af405799c62e2c0ea80571aa214ac49a8c0d01bf17c410d827d11f22c340e1829916b5015e29580bd1aaa01246a686450872037c2e081ed1242321a024d2951a96012434a8dc115f9012694a804908723542024d295017a35546a580490c0a18646a7939d1aa61a740fd8463213a1b0c17a880b0fc24e64109860e8093012408e8c0c80932e2c6a7805701ea352c05e850d03aa35540ed8d530b7203d46a58d4f0a1a075405e8d5503b601246a941db83f620c2024c0491242338a07ac0490d76015c49a85171b2224242da8d450afe16046aa81d1242607a433683b504d2354c0fd91928093015c07a89090bf216d46a2804919c628ec312881281eb015c6a584631aa616e46718a3b1819015e6718d511a9e03d4107826904da09ac60682ad190e0a4402b8d4b017a14340ea89e91aaa1f2c3e886090d522bf484b87fd0dc6143c20c849b096a4a4c6a340578562354c02b85331aa9015e36e8609213a0a9417a80571e522bf202bc4b503b62bf48bf80570d590ac630085170d6635cc2db84eb1a1e160430a80b324750ab66718933125e0a8c22d8d550c120ab46a58a511aa6462484e82a5102205d438088390c990ab60ea8e9b0fbd083e07a8ce31a9e3544107845b1aaa18242d4864f1aa61fcc52887cd13d2352a107c0f519c6353c6a8820f0a66355430485a90c9e354c3f986b30f9a27a46a58517230d083e64380f51aa207a40e2820f1aaa02f435b86390de6354c17a82b11be9083e1488d4f0c1216a4156864f1aa60bd43f987f50f9a1d3417589e9041e1a3c6a58c0d03a213aa07acce31aa2353c49a858b03f616946a98d4b0d2a4cb416a86b30a2e18e46b98c870b02355414881e9038a0ab417a82ef05d603d44a680b306fa48ec7fe8011227e3e22156c6a90ee20ab22d4c1fb25d510e605e8d551aa62e2c6a585a90c8a02a42e382a32312204438084390c0a182c3048d4d1a9e147c35d857f218e48d42fb8c0c887316bc499892f213a0a9432684390c9d1d1e7848f07071a3c0a39ec6890b6e1b42393cd771b0a18346be42c184ca0b042ba856b056a004a0f8c243040e07c2392cb9718d917760b1815f01d225420f3c1e717fd13be7d281311fa513ae2db8e4088c7006407e445d9e8a3d2c24e8eda87c737bc65b81ed177d0dde2ee84eb1ba50a7618483131a1500ce20d86a50976118c716829d07c6207c41088250f3e1eb43e3924508ba13bc019872706ee1c9239bc1fb0d851c6e2b492d88d7b4bbc63a8a828bbb13ac50744518bba1af41038b6b08a23b0235ecf0308a23afa0bec17b02fa1eba09bc77d0d7a2eac09b8ebc8d7b346475045dd8bba11447624135826a1dd2292c34d12fe1492355c5dd07123cc232fc0b3237517b65ee8f86890b003424245e3871a3cda2eecb6b2019174e1c1838101423cf22c7d1e925b21bc22adc0f3213914961fa850289eb29246e544ed96c6289c88a44e5a5de2d8c17544df9dfa0cc20fcc7f703f1094634682511d1d1366417911d2235131e28c85e8897b20d41e644a5a20e446a24bc4bb09da275c4f9410593760412240c83521f111e63bf83cc884319842df441f97fa156a206c5ed1d2e1cda1efc6090fbd0ef63f9888d09e90eb60ea8a0687373c4c890435f8c1a27fc94487de8647163492e860b0eae037c3e587cd049e425c3f989f30c9a193c25e875a85bf3c4c5be42cd907e1364896429d981638b2141c2930f2e07ae149831924d906be272901c8357035c05a840d050d061635c82cc81c700dc857803d07a1036e06883d0811b) (q (ReplayFast.packedGroup 6 0x92e13983ab074e12ac03b85fb0042003414d824b18660bc48e691bf010e08fc4e5845484e74cbc174818b0bf62992133c5fb047608fc87c82190e0d08be3048603045d091e0d2819d062241fc05a41e7909e208c05541b5854208ea0c9c3951d59063e0c4908882df00dc2ee416da3a2062a0b4c6bf2275059e10b830505dd055e2868ad4828705ac00c4109882244c201fc03f01d2055c084412783da0002085c41d078503b634f845f0abd039e36b86611a11038666f8cd50c0e336a03ec07d2379037664c8f4e81b3036434a909f1845036606e8d9f1b4a036400c8cf881bb3ff461140d999f236946118fd11846368406c8b1311061a5c5d08d9f04e214340ed8da681b3368407982a312ae256c6d180d91b4e46242d4860910220a942ad87010a590366611895d08b60c3c41f86b916260a4c2e58b890e4a34d2068c17b1c6903160f380c503be171c1709014818b32a460340bfa38202ee26583b904ce1bd205cca770c2101fe19a8467066101f6305860917a1014e24c83b2809f0f2c40c915a805f0f0490d402d821a04240768444805720648a240019e2a018c03f8f150056409c068902d018a3e44067902300020ea47fb80b906f2488c38487130e621e6c2039035005a049c17285771fae03847f7402d81a240b40628f910056409c911870f0e7e033c016800107523fdc05c868f0d1602dc04e8e6b065a2ba40c7800905923f5c08f8ad2805b3c54015902700020ea47fb80b90d1e1a2c1bc80d1205a02dc04e8e6b019e03148118f91005e488c38787110e261cfc37f879b080e40d405d9025048a064c13984010012013c401402b80020ea47fb80b906f2034481680b71e2a033c06290231f2201a4912902900a60f5401680611f6200ac03e870907ca1c548128247213640d2016c3a91fee3c540628f91019e408c0008379017e049c1728fd71fde201401640bf865a2b9205cc16902ce40940938fd6800301fc1ec9029081a3e4478a80e7204e034481680cf20460de40009035080e1e64385802c8003014c068902d07aa02e481280010aed02e60668ff7019e408c03480bf0e1200b2000c02f01a240b419b83d500a60de424c80b91fde12ac81581b50f2a1e1400082a906b902e601780cd1fee033c8118379016e200405c835b048a036406e8431204a3ec405d80390215039e9b88f14800303347fb80d1205a0f541bc80b719ca27842718499080a1e6439987930e1610e41ed816f000240ac7d884ab01ce3fbc0b68142887302dc03e43e585ea02fc19688fe87b310e403f80d1205a39ac05083d920660de4134864b23d20d340e185790cd90f662b691e880ff0344816903100fe13a41ec407fa06210347c880d1205a0f5c1f287990e1602dc03f4439a046033c78a440d818a3c521f2c37901a240b405b840487b33fdc1d4c0cd1e29013e0278fd686f3034481680a106f20ea4819839507b10ea61bc871b075240d21ecd23b204d0ea6068902d07b20de405b80a1013a431c815837d00de008c0088f152172033c06281291fee408c7c88fd7005a091c027816722b90de6068902d1e2a40a41c39371204d00b60169171201103460688f14855314ac05e422f8a1a023c4a083fb081907fe0a59190833703cc7a94095812a044a0a7c4550cae48140458ee480e734ac0398b4281270c2413e8f6914760fb40e78a9b019645d2039c14f0612319c04985fd13aa066c7b48a3b07da073c0398a9a833743ec049414f98ce024c0ff8d1481272d0c6338093042e09d499b4093829e389c6338d77012602c40a282ed045e0bbc3458e0b1c0e086c201863d0de6319c0a7814505de086c0ff908b045e382c176869119a638a44e4903b20ce0aa47f381872526421425c8dee8127053c6338093033638942fb926d04361a3c2f4419b812635dc0cd83791c52053c7138e0b0e7237bc925814b0d2226b21bcc14f03fe269a049c14f18ce275469a80a101263ffc725419b829e389c63381ff19a627541cf883b024238946f7898307f610cc7058379033638a45c18d3483371aa425c819a86f3389c2d88bd4829f053c70d86971326319a165c6010436131a0a7c309060a319c0a785f7043643cc2f4414f9c4e0c2471481ff19a61aa417a8e2513a6207c3e682ca804f053c01342cb93d22f520ffcb4302d60c0c93981ff0cfe0b2c36d917f04520de2165c16b03fe19fc1658e2711062d0a165c1ff1bae382c35c8e2902d6389472c813f16da207c5a187b51fc646646f741ffa4e6319c10c821705260c0c1d481ff05950ea6181805686f34a540148e1a845f45fc117827d18cd08be633917f0346057c117823325222f5470d8b350b7e075473386da86e328dc5468a8b242a2a421b7c87115f50bf6228877485a7174c1c0802302563b42156c00f1341097e77b8eef071e3bc2129c7531e3d02ee05d909a80e344d4038909a8443126426b421f82d6044a0bfc57d07f2140a0b5ce5924e6087c1498c391fa20c0c12786450be241a412f82210bca0ab4169816b05fa0a04846884902fe229409d810d03be0dbc1298ff309de27ba1b7ce690db50bf6335863b0665094e2e482a304a60bf20b5cc39186605ac8468bc684a7094c1f291b50dc2184a17ece650db50b4e1d48220855b49cc110824f043e0a4c61c8e59060605141d4910304c3067c05a4221849e) (ReplayFast.packedGroup 6 0xb740d5c1a31fc60c0c9398e5902d62dbc8bf90e7043a051424381ab0e520a1a150cab5020e2f6c0ec8ba5034619d400c8e0f1795041e083848b03b22e92083cab50d2a229c88481d9174a041c68386890541041e71786cb056e1a442128fd522120fac0d18c3309c2041c65181ab1f510ade884869505430c0422241d983b22f6c14cc695213e2d920ecc431176a0ffc0ec86c516ca202c3cf82991ffa0f845eb81fb1c0a2f2a14cc29917b6050c8e38bca853321b45b2428385a6412a12bcdc103e5083e0fa8695213e2d520facb9916f22d540fa820f017a024c5cd80190d3a462440587cd0fc22a9417f816b1729083e7fe8b5483eb03cc00c8ffd012505ee2db817a83e74a5404941b781e64622049cc1304ae06dc674827d0bfa24f4163809303f64624581921b1a76083c34281f3096a07d46b0917f0ca60c14183828c83e7202484b82c7225e454417a924b1ab1024e13e85fd0436024c14c8b0c81273dbc35f926d0b86024a0a8c45502a106de0db828319120b1c0e180490d4e0a846b780f30d86202484b82b703e6358215bc2c709822db496886051ad60d1c6b441b79ab20a846b782c70d3a070c1418c8901e61b0c404909719d201240db816b1ad50a861418c890d6a33a20fac1f5058d0a0e15180a904af35bc34a820fa13e304a0fac4bb009107ce16381c301e633a40b58d6b0e86068c58141e185c6330a0d3c1ed1dbe4464000418b85ea329a0bec79f0f6a042a0bdc257041d05b6358828282a7167c4968f2281ff1b6c09083bf24c1036e18486b70de618ac6e7829301af4b3431a40d58bb20aec7ab407da37a01f48c240cd806e018c9b880da817f19240fa40bb83aa1f349ad40ab83da016e000805988b2323202ac425077612ca023c9b90916011a01fc4cb007e015402d81f30156016402d8af68157016401f8a7513b602ac2128492815700fc58d86370996415c98888df030210ca02cc43b007e016c2658b1b0cfa4c4483f863700b202d405580bb0d6e02fc82b8b9f019a146c34a834d05ae1a549c487c50ad6159c05e842b098a1ee484f89d1153d02ee988803f163618dc02c843318e102ae06980d718e1016601f817d099a132c82b818109621a5444b403f8bc200fc6388059099637cc20480ab0d1219fc43e40ab817618f41dc403fa622132c055803f0342054c46f84b10d1202ec1b080be807f132c01f8689095a237c06a84ff0c760c6c37b816d073a19e206ac4cb007e1a2425683490d0e02ac21d80d51bbe45a402d84fd05b604348e18b0105420784328403f8156132c6ef805b08ae02ec1dc8b93021a470c580803f0c79035633e810c8157132c5dd9311099602ac06a86951056294c3d783d321fe34da06ac0ab01aa03fc0bd805b01561d3c07e9311099646e466880cd05b62c047e18ea881ab1d3c26580d5077103fe055874f09961bd406ac689031612b2055c0ff034e035426587af00b61bdc37a868911be05dc988863101fa12b46d892ad073e181405e8b350b7a02ac16d8f72815701cc21a8cdd195a02ac3ec85d081ab069c26586f50d1212b41a487af01fe016c06a80cd05b619420d3c0ff056e132c0d3809f0142031c16485e109e90b2616483b92506180c02d80c48593016c31e91750189069e0bd805b2622132c1648b4707e61c640d342c982f603fc15b805b07721a2446f82e7034e4cdc265805b1b96031215bc05b26220adc32f83d2856f034c26586f50dee1a2412d84ad07e60b2207fc9cb00b6132c07f84b1095a1a2437a80bb07720b9c0a591e7172618f207fc4cb056e1bdc1dc868911be03fc18d863a81ff03fc26582b71b96219a15bc9cb0d2e0fcc15b85da85934c442658849168e216c46f42b79ffa132c6db863300b603f460342a9951e075450b42a587ea4b1a150c425095e4a9c1b98828853738ac05b42738b6e0cea01fc7ab084a4a9c01f88f484cf0c4424582470e3e141c2688432830b0b840c2412b856e04aa120ceef045704c476541f3977603f20e7cbf90a89021e26784d1211902062a78558804f021c8ec89cb0bf608ac01380810756062c76b8938836339f46304081810217ec14d40818bf6212c04040b7875a2892040c22b0102104c20580b7029b073c17540b7845617ec04382671575020604385fb0456099c1e68043018e03240408fa9157502062fd83cd0456021c013826700860324335866f04e615ac2a680b722b6191436d8e371c7a38e410381b1048607cc3a2875f048238ea013c5fb075e0ec48688ff50bd6009c0a6861f1eca20d4040429b80164c041e742738bf60f34531804284cf052c49c424b802e3072115c8a50bf608ac1d7808704961b6c3428d2f043a062c61988b1074e4e741d5868518661a14697800f043a01d441a836d21f23aec55d8b710f9d092e255818a845717ec36d80750bf61a0c342867f148212b4115824b079908ae34184ad148219fc34280750456092e20788350b9630a2115c68314d612cc04382e70bf6010c06480c7229d021e2fd82730496295c4e586db0c2e2194115823f0472021c10b8003106a19aa115c24b0bf61b6c3418a6b1396185c1748a5704e64e741338217045612f2133c8650d0a185c2fd823b05d6021c89a866b08160c540e780fd15ed092e13985fb09560e9c12586db0d0a219461982ed05e24734043841304cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5414b8d09034644244b58fd5261a17fc07785c1030610cc18890888073258c01c4115822a4dc42e98390822b0a9c147839680734e742a681150d1200e208ad1290066288408a84470092167c2a6869517ca307c0f6847f02023f247d986cb09cd045602491290b3e03ec5f2829103da04f40ea92951869039e88c8b3281bf084c8b2406583da142c0ea853f0faa1d44108403980721b4202dd08b038e1d8a01cd2950b8100ce06f80650072049401986d50d161a2485b9129020e039c02d81ed19be32ac7de8445021a38bc66084bb20ba398486140e781be00e40838065024a00cc36a8689235e44a40738e2f088a043408a8127195628f42348c9a822b0804101800f013e42bc75440e7820e02ac6558a3d08de330206fc0650daa1a2407380df088a1e3206fc0df022a075436b85bb00ca00cc36a86891c5e1114817810d03be3e8a073c03301cd045603280330daa1a2410782c701ce11fc23984451739039e7de80611e91037e36b85bb024a46bc894809301be2dcc5d782c706ea11cc08f828281bf019401986d50d12037c717844506ba043475440df8dae16ec0498125235e42dc89480df194a333451b8cbb06ea12ec239904b23d2417206fc35b0249019636b80df0b76019404991af051e04948178c3503be0dd432180b72021037e03280392252037c94a8cc881bf00e409291af225202ac0834065807244a403280e717de00e4032912901ce23cc85b8cdf0a56049436b858b0daa1a1c34591af020e075406f835f19ad039e81791af0dae0a3c894836d00ca14ac34a81df0232016407389d1041e457c3a340e7a2521b5c032836d235e0a3c29581df023219943a38be080cb1b5c2c5803306aa0a44092850b0a5600e436a869b0d161a2485b852f27821f2c3ea90970eda1dac33d81d103aa039c17a82af00ca04548178e7c822b2d345968e2f1cc1019608a82f5024a1b5434d86870d1646bc85b86e50dce183422980650b0a2d6406f8bb280cb01941948ecd058d039e01c810701ce0cba0f3c3c11a1100e601c86450dae1a5485986d701c314ec6844039824a00cc36a8689216e44a401c81e7195e0384666850b16ee14fc3e987a5046233149228204846338bc57140e1807242dc89481e7195e191409286d50d1246bc29581f306ea03842328205888a327a070d04b25b220f4070906083cf00e40929129046214ac0f9829f03ce0a64102429f807244a44b18be4846319141184205957238bc5f441e7a2521b5401c81250532081414f86870a92049414c86450daa1a2c8d790b72252089417a830503ce0b2c65f8e2f15b90896197822505d50a7e65d8e2f15b5081632286d70d2a14ac8594039a2521b5c8d781250c8a02ac01c85c080fb154478f403b87020e0c01282048073049401986d50d0e46bc36b90b706c200ec85880cf0a921e1c857920700fa00e47e0403ba16e46bc092836100660a7c01d833486c3083c3a48d8b25b220f47a4807d20920e4c82d429f8f0e0cd403e811b1f8245a47a740df81be3fb4477881d24d904964b1829f235e2164092423184621b5a1aec64900c6069419a429f8daa46bc7178fff159102b642084da80670d7401991af0d2a1ef47178859213e0492019d1af01f61b54344912900660a7c056844706c10db603291df06690d860558b9c815b46bc894805906c202b414f80330daa03ec34491af216e44a400081ed154e43ac253897109ae22dc82e846f13d902b614f80330daa03ec34491af225238bc22380d90976016400081ed141a144423780ac86c30a7c01986d501f61a2485b844717520d6e0f6805ba35e44a402d429f806646bc894810101560b1a056cfd920b900ce8948033015a04044f840ad80660d748948ad680670d841ae939d053e1b5c89486951c5e00cc6498c9b01b20d6c64a80ad213e0462019ce2f273a0d8414f9129020228cc0198a3486c30d748d79129192e040451c435d8daa1a2407d8446853f42dc36a80fb22521a242238901193d00ce0809129147a12ec4f9860b0532207c3e68033053e1cb21adc5bb19360a64642433b87360df219bc5d71c561412196c4d109aa361a099c30d279e04cc502430d93be3a9a17fc56923c2372a178c2071e010ba65f5801917e10a662358298805b00b422542e38d2a37044f740ff85d2297c07f8a5b05c6024c0a18a4285d303fc42c8a5a81ff290c94a82e905e2070c1638695017a024c530850d0b4a27a40ea86090f961f5428790970ed61ad451882910d5219ec95886e50dfa03ec24d82f513ea03fc52a42f1a73a0ba652f85c905c602f40498a610a1a076c0ea82c685c73ff450f42db82022a9a169c31f25910b1e94a8a11141227b4163820f05a6285c241814308c6169c3638a1324e6202c33982130fc228349cc8ef90c0a116c50c42d3a52a3e7c50842c7940e258c1078a0713da282494a8a11142e050c23185a716de28341ac847d11d10a66201849682171e947064107820e042c34c82971569042e5c2829917b6041c5d28ab5178a0b1c5ba80f30d8e202c3cf87b5020e3f8c10f810b17790b1e14c8bdb0546006494a8bca806b0b1c01a42c98d061ba20a6cc39029904ae2e485a881e303c409542c78c5a288a15dc69113990ade0d187ea8543147c293421d813a0c320ecc16b18ed041e5c288a7156a041c0ec8ba50542) (ReplayFast.packedGroup 6 0x19c94a88e7137a2714351821b10e6058417a808f06250586372884f0c0a3dfc116406d808200643f0806f00da175490e9285045a18142998ffd138904f60208019252a230208bc80b0fc203d408b925f0f6a01ac037813d02c205ac7f181a482c303d440581170fc2497c0b5887a827b01040a188c6822f202c0b081171016058434b86590db5045e3f087b50082019c035806f00da3ce409e9285045a181422d88d1052649cc1818219251e09444b79241110a045c4d141618fc205ac4de813d250a13cc4e240f5916603d4431413d808201bc0368827036d03d60cd813d12460104037806d035a202c40487e1212e03d449585d5123e310417a855b109e058207ac1ad10161f843da819b027a248c020806700d601bc14981eb1d1a3cac48f80f50432243492f822d2482245c4828251251d06b6020819b01e61b0c350890a833722cc0cd9295122d066e02088d50d4603f409e892300d601bc00385a10d86202c3da81ff121a49047158904827b01044e5891700f6218c033813d0be222cc43a884b0d02219441b917524da020c18a413d8336272c48b84e3008201ac037891f24be22cc3f187e707ce20343dd8905036e490409e419b83364a540d68916833701040cd891f03f606bc48b88631ffa044a0d7d3131186497a0cdc91110c6010494a891700f622cc14983a303fe49b4495890d05ea12e40cd41ad83aa22420d2c997248238ac4b341619a3e08b20a3c9e5213d01060208161124d01a6159911480830584440806700d2233402089dd10ea1a047f680718bee086c0d94041919a01a417a8041034601bc0368309060e0c0c18289eb11ee1aa442f89e7084617f413e8685036a0a34041850300e219aa034c041034601b403489eb119a49c47fe89e71156270c2d281d502420f7c4ee412190ea1a14936406980ce161c19c88cc8083058442a804100d205844ce8147024225b20a3c10108f6448a090c1611c562332034c041136626344ba801708c201ac35a812111c61ac484c84b500d104864db86b511c625d400b846100d612fc034cc53108901060b0804113ba22040a389eb00d601bc089814b1fc6059c16788f70d5201a44f38423142a1a1472d8c3307e20832034c14b13d601ac037806900da1914304885f05ea023c09082ef089a3e32020c88100ce19040a588cd0436040c952826f0082451a0a3c161061212a4440814b14d600c4949814705de1bcc00182b70bca333a0cbc56b144d058634a85870db504f6486892b007e2442099c30b02c104662fd917c81df4ed477840eb8e8e094c10387750bc631fa073c017269903468d5823e81232bdc02ac00715dd012e11a81e2808f09f42e34045a33a0cd201dc32f01a20cd201cc01705b900ce01985930b322a32019ca890b4a2a4a016cea504123a8a00bc96301ce4a5400b803b225200e40228211012200b4050840900c600cc0ea80b719b225dc04940338e8e2af2016c09101ce005c01d9129006600e402282110d2a011c8b7802d0a021b6c193832b23b60f041db804b250e06bc225404b85fa0714086804b06a500b600b8047081e45bc0739129008a42d4016810d027900b60238017081e45bc04880e7252a00ec8948039008a08440f389c70896111401682ad0d12002c36885c104ce13840578a7303fa0bf2023c09101ce4a5400b803b225200cc01c804504221a5427f850722f20c9c19581a502e60bf455686db04ca44548ea80eb138e011c02a40eb821a04ec0998f968123039c00b90c701d613fc28383f523c2069491d809081d700cc03c80e7002e00ec89480450422362c85586b31e261b448e2811913dd039e8948039002e011401d929510b2068c7ea9109149a443434a830101ce1acc368858b07f612d498682110db60f140778c5b030603ac219866319460b8c1b840e7842200e489480e70b8247a417e89c10f7e48b40f4404598ae25cc280403ba52a077a00bc96321de011400b8211007244a43c68197035a08141188fad038e1ef41b7837503da406401d900a846323c47da82071d6a23947d9420584e604ec4788fac835b01144b180170f1a43bc32488f11d69065e82a81de808b005c94a8695008a00e489488db04221e3403089631e1203ae0308231016d0116962909f17d9005e8778197055a005c0d680451c45005e8778197055a00e489488db21ea005c10887ef040a03ac4b18663046333644bb843681d743bc0cb87ef053603fc15680eb12c606ba102c211007200cc894832b0df6433c0fe837d05f903ae980842521ea1a54222824b01d608141808746840b1a5414786b30ac61b420d7c2ad197a291415d836721ad065e87790f5002e084489484a7088e112c34892f7206e0d944b181df040a229468480ff016e17041e383c10e8e0df48f082ff0ae2450c867893f061a1dd477381af032e3e3a108c2311c56084454f4231a25200cc01c821105062a9c16382db021a155c3ce876d1542047c14893071f360bd41184283858e084401c8469154d08c695680f105d9084634a9295213e37045af40398072084494a8bae84233e7c01c8aa8840b00cc8948137023207149b340398072258c5604119826e0cac08c405180a226220e3c9f102022b5a09ec13713dd04ce3a3836e824b15040ef4039a73a00e208cc1330ee900e601c81190da21acc4b18c368233)) (q (ReplayFast.packedGroup 6 0x3460a88e588177000c10f88068157357c0688bc1015637f42d986c710161f3405d8ded03aa4c4c6fb81431a3502ee7fe8c4c815702ec0a08d1b017602ac528817b12c902ee68d8ded1782075405d8b31149a3bfc684860303bd02ee53f8bc1002e16ac36782d51972371408f8b31149a254c76a40ab815637b45e08df101ba32e40f6859f017607543a540dd8d6a346a055c5ff027a346c00b86cf017e048468d813d002e1b3c6f88c4d0156046c06e92d91e860dd46e240dd81ba0d24391411b9bf637c46fb811b028902ae6fd80ab1be24bbc0fc81c90fee08e40fb86bd0c922c5c6fb81458c0e3d3a055cdf1178202ac65c413d827a32e44908d1a827b37c45e0813d02831804626413d83da0a8c28e815282432f046f8859f0bf216ec496812105463dd2090ccb9221e346a068c1411b3a38ac62640819792041a02cc6b70d6201cc35c868b05b21d9c09340018d721ac416e91a70cfe0cc4197800102420164198832f01a61a2c040868b044a1ac463440598cfe1b6c06880010d6e1ae402c832f0662469c358867f0842048459a8c571ee5048613c86570dee134c8ee40d180021a2c92586b90d622b8435c80d080031adc35c8059065e0cc48d386b10002068c0ce8c5718f64a5459a85bf1ee62b84068c01915b50206143825505d5000635b86b900b2000419782690d621a6c04084b50dee181406881211dbe04f40a285351b1233020a2c145178638242d78d88828b049c08385951b1104f609086b90d6e016404083311dbe1ae435b86b10002034400c818d18ae3ff459a85bf1ee632cc2aa8ca482431ae435b86b100b2000404080d1065e12d437b825b0662034c90382870c360cdc0fd871681a301cc1f181e1096e0342040c6b70d72016419886b1010205145b386b70d721ac402c8001028a0cc40c68081024204f40f68bf0828b0cc40c686b70d72016404081211f320cc40c686b70d7201640408121027a051400081ed17d1051619886b70d720164040818d02423e645ae413d8d6e1ac40398c510aaa3112090c059186e00045ac81ed17c903466568127176d020635c86b71dbe048400c813d010203446e840819dbe063435b869b01022ec46e48dd50b5e11b44c040818c023b7c35886b7010104f635c8121031a1adc09e8f9919622ee40938de2827b1ae409080191dbe063435b8555027a03446ff413d8d621adc343868b027a0894720413d9dbe1712090cedf0d621adc03980d10c0202062e280010d6e1a1c2a1813d042a02043758120827b42ec1bf8121a0c6154c82640d18d621adc59a85bf01a2418c10a90ba81a31ac435b8b350b7e418c3758080815f33ec682891519f902366c981d512aa02346cd8e1319ee30846ca8b11003205ac35d82931b2e0bdc28681db1b39023634a909f184101b60578307028a1bb2001c32108b60c3c896883f24e605ac001821d090d01360268699213e28aa026ca0314563ff409e8a6d00da2a140908a97151e034454c808d0b9a013452f408d949e023c09e839f2452074c0cc818d01a22a64547898307f6180c527806d150a048454b885702aa29f40af8a9d06124a0c0468b831701057e83a875909e10556047922924d2110453540d1949e04f41cf827d0bfa023c794922901a21d8209ec13d042628ac5368121152e0b1c7fe8a8f248607543f18781105a297a09ec155027a0aa20aaca2b1ffa28ac0908a97151e293c1638a0324e628fc16e81551532169454a850f00e6373c3c141558bfa23e413e93bf161a08ec0aa90de80db293c090806d140628ac0d18f290c06428404788a124ca09d428a899b1c560bca036ca4f02be280c0d1806d24c9057e0ef813d9ffa28aa090c121252a2a3a090c121153a293c42b8a2b14060c2414e821b0cf2246c04182ef030618c2090c1210bee28aa090c6dd0a5604f452788571456280c10d810302e207440a78a2f05ea04820a7c21b05f104f651582c7149e3dbc0b58073147e0b740d341178b2634ca07ac5f51ffa4cdc11e8865029d026e37d916a80db38ac086808f18a901ae1e3815f02c603a48e1406784320942020c04100ce058403681fb00d6010403681fb0336045c03380f5003206bc0db813d13c501b607a80410286045c0b08067008201b404d89c52312162c45d822d1d3e227204dc04102c201b447386a3022e17c403380f52436257c4bc809b1275066e08b816101ea01040cd8019034a27140d981ad12b208b20d9c161008203d40cd801911ce1a8c0338736835b058402080f5033600640d289c511ce1a8c03386c30b3602f20d2c0f5022e05840cd80410032019c8c4858b03f622ec116859d1139066e0cd806c827b188409e406d8082019c0db80f3022e058407a806d1389066e0e881d50082019c0db811701ea22b4313888882c3272c08bc11700ce010442890951309045e020806702c2010435086a3022e23720b0d30f0d8616b4107413d99ea08b208bc04100ce01be07983370d8d01b6310833726a208b2035c06b0d4225e2035c6c30081019e07a880b0fc2019c0368117004e202c3f087b5008201ac037813d24be050c4cb9241114a259a09ec06b00de263c92088a512bd045e02089bf02862762036c9cb1ffa232a033c80b01ea010408b8019027a01b40338ffd0cb226f4184821b0ca9019e405813d00da010400c8809212e) (ReplayFast.packedGroup 6 0x1cc7b78d7d0a1a062c43040d79396024c10781d519e2323c1488c1b0bfa02f46c286a90092357490d8d43083a2dfc0398f6f1afa143437e87cb081e462c9894049983633c42fe804910f22c2a024c0490d222c2c0a58a6b02ce0b3c78890be809301244a784b51866009c0e180d7007e13247fe8d8501b6024c35382f50dce207c3e6820f13d235f40388b0a81af009c6198b0b0296436c95280d71359036e175821d1565035e06b8601214d035e6c28d7d0386182425a80490d4e1b8c40f81ef0126034460d87cd0d221a349898d7d1fda4a9461386d301ee052c15540d183aa07d205dc07b012501de75c8b911d5d01d63678ea880b3403c3248f0c800f001c03a80590a56028c037880b0fc2002c03b4059a52a001c02c4075800e002c35f929500e9026e0058aba811f17cc28c86bf02d217140c8407580ea024203bcaf302ae2bba03ac1eb157500c603a80772421001e0188007011e02ec00586bf17a60312047c0310146051c005807b13962ffa018c08f074600c2047c03100161afc0f59295018900c6003800b0dbe001c00589470062002c35f82e1083d00c67fe800b011e002c003806f10163cac36e817d01ba344468b93431a25001e0188007013602ee06880a310ea002c2168ffd0d7e02ea068c0a3085a3ff45fd40bb8b7a21da04dc09b00f6026c05191c700162ffa04dc03f00de202c3cf87b517763b3c25a813f0dba026c06e8c21186221fc052d2951885026e45f84a0800f001c04d80a5063e0c8400088cf13960934211861710ca470405a86230106433204dc6bf0136028a052c9cb000e002c19b83a30f6d001e00580071575026e30d889512b2054a003c0070063002c35f8184800f00c4003805980162bba018c00b014610b40de86bf05b22b4c57881271545000602c809b000200fc05d80a50d621ae405186b700e64a5401885cf0d1603447ff8c3c81a3028c36e804d0aae1e8c3ce87e51c221fe466e80df243902ee052929500021adc358840f0bf64c5447586eb0eca37ca052c67f213e1ac435c8c070147002c07e409b8d62028c04d8c2c81473ff4000803f0d621ae435b809b00e6173c64e8dad16fe2e9a04dc6b90016069a000c00100161ae407e80598cfe203a018c50b0a26387a000d29500621ac435c8ccb179a000402c40318146026c35886b700e62dfc2e78031163a106c59340a38d621ae433f829715c1026e358867f1b822ada043c14106f5015e11b8a9e80174a54005400186120002005c09b010e002c08980570d7e0b741d2409b86ae002a043c3090d7e002c4d380578006002c89680570332116c0cf890e80af015c005845b225a0c3c41f9303013634d40c190be80af087c005c05701a2002c04383091a163ffc4cc8b888137096c64540878016035c7b4827d147617f408d80438612206c7d481211b8d002e005801d80322b1a005c00b003a010c043912d061e026c19940878016035c35f8087002202f416f90d9037d021e05e80d701a220fc00586bf070a021c9b884950721021e06b80f31c9a02ea021c45b00161f7402b8087004a010c53982cc808720fc83482810bf60ecc02140878d7232840b5829317bd0076005805701460b32005c0d101ae021c00e800b00ee07945e792f30149021e068832108b644b441f80f301ae02f406d8087051615f423a825b0192033c2fa88d31496393496f40db81a244b418780d7017a31f440a811481a3015c06881d901b50346068907f06220c2453391a7043a3022068c0d101b71adc35f8a0a81a3015c310912d01b60c5c068872081af33bc4c5830921d1015e18491a7095200fc35f800102c21bcc16e80f302d649cc14980570c5e0cdc06b8219032e15d434c84911d05058600089ce823b0b1c0cd820e822f09fc7e740c3891e005a057c0c307ae05d40d9408f97ee023c7fe8cfa811f06b40d28d0300de202c3e680f317ee2b9c04780af06aa14dc9a581d11e4a33fa057c19d1a0206b40d28d0300de2044380880b0f9a03cc5fb80af19fa25a439d83fb03a21934989811c815f02bc0d740ed81860f5c0b040af835a0a8c0ce8d010a16163408b8d0300de1a7c709809710221c0405780ed15be193406181f104861d02057c0af1a0a067468081ad17ee181c0f58cfe822f02bc68281ad033a15340b68bf6815f0674680852b0a9a1b740da8117015e2dea0dac19d1a021a9430592e50f922dea08bc19d1a02182c2c681b5022e19320dac19d1a02182c2c681b50c9e045e3f987cd022e2dea0dac3d702ea06b41518903048a030c0d9d23102c106be94a8cfa835b069468181a7a52a01ec67d41a592c62fda032c58d00c90476302811d19fd06765bd81a51a06272c67d819d128a33f20d2d02f17ed06760ce90e90632241c0ce8d9119f601ec6818d8d0bfa2fda0cec19d19fe3dbc5fb419d8b92341494a8cfb0a1a4e740ce81db1a0506760ea8b7a833703bc2ec825f071e08ac7574191839e468a0c0c25d032249c40bb819b03024bba0cdcf691a4e28ea0c0c25d032215ac2fe827d24e21e2c7e581771609014615f874880830104028417b80820c8a02fc04100bd0586020871c82bf0fe43778de482ab30fc02641538b86272c2e241518d9e32820a2c18103061eba0a0c6cf098904f62458016824334747d4411b8c5209dc33440dd815602f434b825715fd))) (q (q (ReplayFast.packedGroup 6 0x345dd86b10916019402e937100d21da403e88a900ea23c40908bfe80fb010c006848b00d2140c8b08dcb0d621bd43b28247064e235a034c6b121321ac45dd805d01c222a202ec00d1b96010c001805d0d9e1c6c26281730a0501765dd86b1213222a2021c043001a122c08684f71b6e1ac437a84fd063a4c0c2194043801a13f4021808d078a058a021c05d001a019435884f70dea372c0348db700862eec454405d801a122c03286cf00b901a6184828880bb45bc028c8f11d510036073805113820034147834105fd003685b89c100a20c84358805d21aa04a400480f1001a14e4076405d82f6051418c91150f5e42dc4e0805126e20c840b8805d09f61cd40d0806901d6000a034d11526de15ac0ad405d828a0c6488a90b700a24dc40b8801700ca00fc2838289143a04d409b8345029d014685b801705ae2704358805100d2163a028c07d028a019400b8285216e0b5c190805d02e20144001407da16e005c0a282d7064201740b889c10d62442c46780b90006163c0b491b3082a056c03e4069a0fe15a4034811482b713b40fb935680a342dc00b82d7138201f402882b9056a059c2e0878709190516032801716a501760b9850700ba1be401b800d028a056c0bdc065002e2aea0a2c03f028a0af20b8c0651382077c29e808c82db3b7424e8f5a82d3250c00141678d6244542b0856b00123e2a0b0ceb903263aca0abd1e1010d054e358832d02a641fc0e680b5063644520a9c0030b82163c1bd407d80fa1dd463f86ab07120bc205cc0170d620b4a007c00f0171053e00782c0828f003c2924141801e27f2093c00f1299002600780088243003c6e0411b801e43f208bc00f101d0456007834c821f003c4d5410b801e36ba081c00f1d2903fe0078ef281ef003c74540ed801e47aa072c00f1131038e0078aec81bf003c30840dd801e432206dc00f0d250366007829681af45941888222802b00540948429089103466fc8c24812b4a5403dc07b0039024630d86f0803b00745ff8e2b003a000c35f800701fa33ec0488bff08fa07fc068805502fa202a00ec00300ca007400c898700160344405879f144a30942ab8c34803b0064032800b0d7e000c00e805518c20ba45128489211e20243d486471869007600c8065003a025456340d1a24e24a2067c00f0db6068c035401d80ca003c36d8425003a29ac0d1814b271d0296007842280ab003c02a909f1b820292066c4c5000502f620d810b0aad02ee1b1836b052902ae2d580028153165c001409780e23c92049c2fb0ef603b2046c00f0db502262d8800281070c0c08984a322fe197414992731cb22f7c1138149035628b2036c00f23ed019e1ac800280cb003c84f40018002328202ac055165e2bac4fb8ac3252a2aac00b80031652075423087a71c56023202ad29516522bac005814301562cac34e850d012e2aaa024c2a300a9011e00782930d723a340338692801f003c36c80cc807b211c06c400f801e00f42078047009100f60248003001e00f436c8c050cd6391c1c683931c8a065472140498d2a1a6404140478d2a1a643c7400f801e36f4726403d808e00f400186970d2a0fbc0f788650c3207ec46c4047807a1a5c34a804910b900f634b8695008e170c1f78e4d019e00dc85890af00220e0473d916f0079011e03686970d2a1a6403285c710ca077c0238e37076a0d440414047819e011a041c4931c9101b634b86810d2a1b6475b90c70bce192472681ef03f621940ef83b51c6d00f600186970d321b6473f8e4d070e39e42428369007a11e2032c6970d2a3fa2024c65b0b8d011e36c80e2801f1a5c34a81ee8007000c68480030d2a180c12b8abc8007000c00780470be217dc2f980a902d62fd2023c00300ca020c0378809212e202c3e6804700da1b74024800f0006319410d92950126020c620807105ea3c9433881d101e614c2041d2950176000a038c083011231041498315254a3fb40a4855c808f003c0238bf480db019494a8cf280cb003c023c04700050126001800f15ca011e0a181f2801f011c0078b070006011c0078abd03e6118c5729273042e084c72c830300de202c3f087cd03f64d2c989907524860d540e881c3073e17ec08b92711bb6433c4244047800607cc231806f10161f3429580bd03f635fc0689312801f000c0f9846300de202c3f087cd03f6003c286934b26260d540e8834f0051003e001869d03e6118c6768c171fc6356c7158d3f1e4e03fa001ccf1161601240e18003252a02f40498d85001e35f408981ef045d003e94a80bd1b0a024c02481c3000635944a7894b02d6323c60d821b020617dc0b881d1029e01cc032817a8007000c647800f0612361435482f50092070c4a78c1b1ffa083c04981ef01ca07546df80731afa01c428f8fec801f128c16e8003834601b402481c3129e0a4c0b59273060639640018d7d22fe05240d58d850c12089c0b1810f001e31e406d8ffd008e08a40bf81ef1d121b6a024c0d719e23964024872f01b9012667880d706062c2c0248d5d1aca087c77c878f04e249c46a18d85031a4a6426c40dd81ae33c4939821302d635f41078e5906060a4c4a789cb000606040498f8b03aa1c9c1f787de81af306c2fe80d72436350a06bc9cb017a36140248d5d01ae359425c820f183633c413e8c8f05221aa4049841d16fe) (ReplayFast.packedGroup 6 0x2609e80fb0012003c010c065009d006e19a808d019208cc03f400f827a316c0d1803702ba1cbc0344009801e002428180fb027a013404882dd22de006c010843d006a176489985c6804344b409e80fb0892002c0108051006212fc01f40219da604c477a401b827a38c416e40159f0e0e64771400981f604f4026809109c613dc02291ad0e5e25cc0c380210036008c161801523c24dc4024808b0082002402f8f6c8117171c19e85c48083013415f82c301f6002402f8f7d1dc6035479180c107aa0594020881680bf022c0f7851700bd01269b8800900923bc477780871ded012629c85c6808b03ec09e804d012213dc04a84490d121a440a3804501de012477680031ddd01260988ec900063b2a022c0fb012a11243488689028e10a4346813d009a024427b9171006e192462d8049008a151c04b8007026201ec7ef8fe500063f82022d1710b8e0b742e280630f0e011404f85890bde34e204bc547000e01ec80390010006401204ad37101f6489409e804d012213dc077813d01f6013404985d90122171c21e91328127021c12040918896141c280913d132a04da007c13d034638ac0274005800a02441b1836b0b16023c359800e800b001404880bb251d003e28b80050b160df42a580b3001d024621e873c811f1acc28b8013206e036a01ac365000e02ac0328034803b0214047801d1df22ac2047d0391df22aba042c085015640e477c8b38811702a4042810680070e1c0014087871e000a042c59f0005020e1ca800280fb0e2c001407b8b46000a03bc49909c101560a5805480e7224c06b407182d6020a004c1870011003e007814080df04ec77f402d8e1a176401681311d7e0824760404383be1da49b88c3f016e3bfa003c007008501a60038154809b001c026405f800e01ca027c007159d01260038b4a807f001c5a74035800e2d9a018c007164d00a60038029252a010a00ec5910005006625780548017109402a4007807e0064087800b000e1afc03b8095018a023c74640198032001c01f929500f605ac097801d0bee086c04b807111c211548ba80f50bd226c404582a0803b00fc94a807b02d6013a00cd2950032007401f801902d62bba003c019252a0074149803f0a3e012435d80db00de202c3da80f3252a006435f803114f6001c61d803500be03142e3800b09ae1254843405f80aa106472b8dd8800f00c401f851f0d76036c20c806f10161ed494a8019000e01a430c8dd9068e0e7c02f8054806300fc35d80490a3e036c94a807d00d217d428f80310c32103c1a38159023231240b5842f17e63004242848080fb2294034c03f00924a5435f816b01890126024803e80bf0ddc24f4035a52a00fc00c86bf096a0ddc04885c70069012628f86bb2142036a023c403000500fe94a8047007e00645634047808e00fc02480191675012601f8019014a2cf40fd91891012425c40887010d3a00fc03486bf212204ac94b860913a609b413583d702ea017c17d82a31086012202fc0190ef221bc02f403f83f601a400c806d00fa011c34e91891016204440487b50e02425c03d82a3010a021c72c8fe3027e015404d803f134a380c848812b252e274c261826b012500fe3d992810c1200fa04dc1fb2312202c3da80191c024a047158da8810f01b403e807b02260216032930d0105011e0328019008e318203ec047003234a434e806d01fa01bc404909710221c04151801903f601a469189131a4a04ac94b89d3212209ac057404780160064023800700fa0f9c5ff407d800e011c00586bf1c560312023c0071c56026c051800700161afc149831904920bb40a48105008e0b84382407783d60252034c019252a01945af4027a54e015200cc0650032009c0908aca804f050c034401980d20064037880b0f9a03cc005852b262606c40138069003203cc037880b0f9a4c4c40490970fc20a4c838812103b23482013c02700d200640378809212e202c3f087cd01e60a8c005807700fa14349898e7d0d3a182472e907513a6072c25a817503760e7c37e8419093601d203ec069003201f44648083159501f6034824f003101de034801900de202c3e680f326fa4c4c1278c6a80eb12b402a406b83720152034cabb005214ac027c6bf009d007e00b8003027a068c98680cf0946458c23b816f003e0964219405da18e3e849438dcb06ed014698681aa809f043c062404380ca317a01fcffd1c5636aa012c5650ade036a00fc5030916003402780430cee0dec36691e9218e47841fa834b1d56009400f816100a2051c01f805d0e060ccc04680690ff617f42fb87a118da148202ec18905ca45ea028c04f00860dec8f0834b01c647a2027d1ad0046055a021c6cf0916010c04391e923c216dc0888c3f1d520b1c0eb935903aa3bfa021c48b001a021c86391e107ea0d2c01fca6b1d5607040ae400d809e00fc04f800d0916010c8b0805d09f2014403585ff0bf605bc0a9406b80a20034021800307920f448638037010d0146006805d09f201ac046403f801a122c021916100ba13e426784d1007e02d4027805100d63422028c0850796058c0848eab0bea4312027c075001a1b3c02e84cf0086122c032804f021a014203ac00d0916043402e84cf0086000c032804f00d24894478807680d304344788160809f00fc9b890d9009e004408b83b280bb)) (q (ReplayFast.packedGroup 6 0x1847e3400381b227ba000c021000a00540868001002e123c0038ea926e245bc03190d91f6e3eec050801100060e147dc400180420054002810d1c2a000405f80188003000400a8065153d000600080210d6a07543e28015000a2c5456d8b23007e27ea000c001002a00140868fa322e23aa2000c015000a001c01e800100420014996858b0f8a005400e801f00262c3a00fc00526b100760108047265a162c00b8461097602b4168400180424cb42c587c5000a000400a8b3f00262c7a000c0050001006600a800514023aa200ac0d90042007c68440138042011c00b846100ce25f43e183bc801f0014969400b81123df2004c021011202ac500903926b100167158009005e008400782d50af60084009801d0012005c00786cf0d9a0b5421e8037027a001486786fb0032037c2c1939d196900160108013003a002400b800f26e21b3c36682d5088610f401b813d002a0b1c08e85d924760d04912800503be002c09d8f0a801700840ef80b3023a0fdc09390c700560b1c2ec805d00f6041c607866d01be036c0058523007206c43608bd8800b0014010401580424dc4221843d0046431c91d8341244a00ac05380b3002a00d42ec80ab000a017200ac01501be17b2011c02126e2023c0ef813b004628940558f0c8047176407780931d45004e010801d0012005c00786cf05aa10f40118013021601ca011c021002e003c3668009054a48ea00ece2b0042008c00e939d14e5008e01080091a120f0401080170012003c684812505aa016c096828f26e21b3c3668443087a00dc09e801d04d20ff4192811d005a008c09d8059010a00ca011c36306d60f7483c8ce0803b0084004800f1a12049416a805b0042003c00b800926e21b3c01b82b0802b2fb406e886a801f00844b18009005e00840049371003a003c00a90e5011900760108009265a00c41478f42802b00840049371207200dc01240098042005c00480150c921b3c01b813d007500560108015004e002400780170d9e00dc09e80410442007406690c707060e0405880231322117200ec021027a005401380410442005c00486cf006e010c238903912c60072021c021002e0024367800f182a383c2e040418042005c00486c902a100560108037027a005c00a8009001e3c4c1c086cf008a033200ac0210012003c00a90550b81005601080170d9e00dc81c93bf0049002601b800900c245bc03c917108921a342a3806d1c562a7c09d8015011202ac59e4015a02e407c001901a8013008400b8921006e04f400486890d0e1acc3668963002900760ef8eff1e9606c425c8c4e802b11247a682ad0fb600741008547109a0202005c035097212fc0168bac8013008449080370092010402190c706760fd401580b10016005400484488083008401b813d0082011645284708083008401b813d12423424025833b10b217fc4528065082e27e40ef813b013e3ea431f80450b060102025c021124202cc1f483ed008a160c01b85ff114a01948a181df02760106105810717923c32005c021002e04f401b90cf0162109c005843f231a010411091e11c1e113a020c021002a431c90f8029008203bc01a404991b64bdc22440458042080c06f868d135d010e0148f7d1eba01f47b340298052020c0438f5880533d8c0018f6c802b0054021804500523b82022c08302d9010e7bd80831ec1007600e802080833d847bd80031ed500de01b8020807f0084357811f0522005c2308101115e1cac3b78139249a0aba01ac03511722a1a01ac4bf006900e629490e70ae608a43334035897229c2015c00b00e9006e23484a50c8d003e2dc8017027a1b3c0078963123a0cd406c84708033433c19d400f802e1b3c01a800f019a431c2b8871b003604f41e5802b08920b2406c90ce801f006c0078035002e1b3c09e843d006e06a486791d702ee006422e834310b2014a01bc13d01b100960ef806e8037003c00b86cf0b7238ac03f400f806a005c36785b90132027c050802508860334863833b001e006c1e54025802e1b3c09e80250142027404f809909be003c1984025814200d400b86cf027a1acc6508ce5004a0334863811506fa0d2c03a82e508b9009600b86cf0d6a05e409e86b30b6e00d421e8025006e0b9417380db0a46012c01c833513a2067c0638056807309ec0698042804b009416280fe806f028491d843d013200dc035815f02061a3c29180f8806f028404e833f08ba0d0c08b8052806b005c36780be80633d340438f468043019401040299ee212747bd4021809e045c0328028801f0664130400981d22642003c009000e0194478400981f600240d18c5b0a060f14046400981f6068c0ae8c5b001202840649043001e00340c7400f834603ec62d800901920cd416e806500da4c34038400981f6068c0ae806d18b6003c004872f006e013461f8065261a01c416e40098346316c00d800909ee29340d1815d0e5e4c3489a8065064a0b5436786cd011a00840188521041647a408e4031a23203dc13181270d1a051c4d740218bfe077a007c0fb00da068c0ae806518b60ccc1139143050e060c02a814d18c601da004c1a300120ccc62d9109034605740c1896b019638bc00b897a8013316c88480cb034625ac9868133007238ba003c0fb027a00244e58007009a003c0d1809108c2046a007c13d0041) (q (ReplayFast.packedGroup 4 0x2c001800120722b32000c00b000e048c00681df000a002c0868007000200240418ea322de3eaa000c0210002077c002800b021a005c3678012801b077c006801126e2003a009c8f11f5d00460108001000a002c0868007002e1b3c7d38009202d003e0108001000a002c0868007002e1b3c75180091e19003609d800b80424e74006806500064a54005806718b9002e01080010016019400b86cf252a033c0038a4d00063d8c0558c5c801b00849ce806500060014615400b804201949ce800310b2214a003c02100064e74083400380420014061929500ca001c00181df00160224006800501a1002e001800516ad000e005810100ca001c001400d8042005c00086cf1f5e0184786400b80ca008400b800105aa1184008800b058e286c14887b1252a2892005c021002e000400682d50d9a00140058a9f16b22d445b481a3017a006c284805502ba039499e400b8042005c00086cf05aa001404480150346004c526895300163ae427b8eab001e3e1c1d081dd0ff628a43c48be5064a226a00ac02100020b5400b86cf000a043455c8ac11d72047c49b8f9c8027008400b80010d9e00145268eb91d560e8406780288023004406c8ac48023008400b80010d9e001402380d9153e0434044800b22de3ae2005c0210002005c36780890016) (ReplayFast.packedGroup 0 0x94a8065000604840008bfe80072aec000c0650042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32246 : (runProg 6 (evenMask 217) (s32246,get4 s32246 0) p32246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h110 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7466,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z4748 u14 14) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2038,(R (R Z5242 u22 22) u32 32),Z2038,Z2038⟩,⟨(R u126 Z2816 126),Z5839,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4115 u14 14),Z7828,(R u102 Z286 102)⟩,⟨Z1228,(R Z4883 u76 76),Z1228,Z1228⟩,⟨Z2258,(R Z5439 u32 32),Z2258,Z2258⟩,⟨(R u121 Z2951 121),Z6690,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4424 u32 32) u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1579 u29 29),(R (R Z4995 u14 14) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5614 u32 32),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3335,(R Z6798 u4 4),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z745 71),(R Z4606 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5121 u32 32) u84 84),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2661,(R Z5705 u100 100),Z2661,Z2661⟩,⟨Z3620,(R Z6878 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7561,(R u65 Z31 65)⟩,⟨(R u93 Z1067 93),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2095 57),(R Z5269 u22 22),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,Z5859,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z322 71),(R Z4170 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z4906 u14 14) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5473 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3021 57),(R Z6733 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R Z4458 u32 32),Z514,Z514⟩,⟨Z1598,(R (R Z5021 u14 14) u107 107),Z1598,Z1598⟩,⟨(R u121 Z2547 121),(R Z5637 u32 32),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3412,(R Z6815 u4 4),Z3412,Z3412⟩⟩,⟨⟨Z799,Z4646,Z799,Z799⟩,⟨(R Z1893 u38 38),(R Z5150 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2677,Z5770,Z2677,Z2677⟩,⟨Z3710,Z7079,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4018 u76 76),(R Z7650 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z4812 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5285 u22 22),Z2171,Z2171⟩,⟨Z2876,(R Z5994 u4 4),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z343 7),(R Z4231 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R (R (R Z4928 u14 14) u22 22) u107 107),Z1376,Z1376⟩,⟨Z2415,Z5491,Z2415,Z2415⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6751 u4 4),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4495 u100 100),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1689 65),(R Z5047 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z5669 u100 100),Z2605,Z2605⟩,⟨Z3498,(R (R Z6840 u4 4) u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1962 102),(R Z5171 u84 84),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5793 u107 107),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3757,(R Z7136 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4070 u14 14) u32 32),(R Z7765 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z4848 u76 76) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z5302 u22 22),Z2242,Z2242⟩,⟨Z2917,(R Z6362 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4964 u14 14),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2453 u107 107),(R (R Z5588 u32 32) u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3231,(R Z6774 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4570,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u102 Z1744 102),(R (R Z5068 u22 22) u84 84),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2640,(R Z5687 u100 100),Z2640,Z2640⟩,⟨Z3550,(R Z6860 u4 4),Z3550,Z3550⟩⟩,⟨⟨(R Z913 u84 84),Z4718,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5210 u22 22) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z5817,Z2757,Z2757⟩,⟨Z3803,Z7276,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨Z974,(R (R (R Z4755 u32 32) u76 76) u84 84),Z974,Z974⟩,⟨(R u102 Z2058 102),(R (R Z5246 u22 22) u32 32),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2827,Z5844,Z2827,Z2827⟩⟩,⟨⟨Z290,(R (R Z4123 u22 22) u84 84),Z290,Z290⟩,⟨Z1232,(R Z4889 u76 76),Z1232,Z1232⟩,⟨Z2262,(R Z5448 u100 100),Z2262,Z2262⟩,⟨(R u121 Z2956 121),Z6710,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4434 u32 32) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1583 93),(R (R Z4999 u14 14) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2507,(R (R Z5618 u32 32) u107 107),Z2507,Z2507⟩,⟨Z3372,(R Z6802 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4614 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R Z5128 u84 84) u100 100),Z1820,Z1820⟩,⟨Z2665,(R Z5754 u107 107),Z2665,Z2665⟩,⟨Z3645,(R Z6883 u4 4),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z3899 u14 14),(R Z7590 u28 28),Z35⟩,⟨Z1106,(R (R Z4781 u22 22) u76 76),Z1106,Z1106⟩,⟨(R u121 Z2119 121),(R Z5273 u22 22),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2860,Z5868,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R (R Z4912 u14 14) u84 84) u107 107),Z1358,Z1358⟩,⟨Z2334,(R Z5477 u107 107),Z2334,Z2334⟩,⟨(R u57 Z3031 57),(R (R Z6738 u4 4) u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4464 u32 32),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1640,(R Z5030 u14 14),Z1640,Z1640⟩,⟨Z2556,(R Z5642 u32 32),Z2556,Z2556⟩,⟨Z3427,(R Z6822 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R Z806 u76 76),Z4654,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1900 102),(R Z5156 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2681,Z5775,Z2681,Z2681⟩,⟨Z3716,Z7088,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u76 76),(R Z7747 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z4832 u32 32) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),(R Z5289 u22 22),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2888,(R Z6014 u4 4),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R Z4240 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R (R Z4932 u14 14) u22 22),Z1388,Z1388⟩,⟨Z2429,Z5496,Z2429,Z2429⟩,⟨Z3105,(R Z6756 u4 4),Z3105,Z3105⟩⟩,⟨⟨(R u93 Z631 93),(R Z4504 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1698 65),(R Z5053 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z5673 u100 100) u107 107),Z2611,Z2611⟩,⟨Z3505,(R (R Z6844 u4 4) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),Z4696,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5178 u84 84),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2719,(R Z5797 u107 107),Z2719,Z2719⟩,⟨Z3763,Z7168,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4082 u14 14),Z7798,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z4864 u76 76),Z1182,Z1182⟩,⟨Z2246,(R Z5306 u22 22),Z2246,Z2246⟩,⟨(R Z2926 u128 128),Z6398,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1490 93),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2463,(R (R Z5592 u32 32) u100 100),Z2463,Z2463⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6782 u4 4),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4578,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1757 102),(R (R Z5072 u22 22) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2645,(R Z5693 u100 100),Z2645,Z2645⟩,⟨Z3569,(R Z6865 u4 4),Z3569,Z3569⟩⟩,⟨⟨Z917,Z4726,Z917,Z917⟩,⟨(R u71 Z2010 71),(R Z5215 u22 22),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2767 u125 125),Z5821,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3821,Z7287,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R Z7524 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4762 u76 76) u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u102 Z2071 102),(R (R Z5251 u22 22) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2848,Z5849,Z2848,Z2848⟩⟩,⟨⟨Z294,(R (R Z4139 u32 32) u84 84),Z294,Z294⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4893 u76 76),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5453 u100 100),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u121 Z2963 121),(R Z6723 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4443 u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1588,(R Z5013 u14 14),Z1588,Z1588⟩,⟨(R u57 Z2516 57),(R Z5625 u32 32),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3378,(R Z6806 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R Z780 u14 14),Z4630,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1826,(R (R Z5132 u84 84) u100 100),Z1826,Z1826⟩,⟨Z2669,(R Z5759 u107 107),Z2669,Z2669⟩,⟨Z3656,(R Z6961 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3974 u14 14) u76 76),(R Z7594 u28 28),(R u1 Z43 1)⟩,⟨Z1115,(R (R Z4801 u76 76) u100 100),Z1115,Z1115⟩,⟨Z2136,(R (R Z5277 u22 22) u107 107),Z2136,Z2136⟩,⟨Z2865,Z5872,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4202 u22 22) u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z4916 u14 14) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5481,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u121 Z3045 121),(R Z6742 u4 4),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z547,(R (R Z4478 u100 100) u107 107),Z547,Z547⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5035 u14 14),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5649 u32 32),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3441,(R Z6831 u4 4),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R (R Z5160 u84 84) u107 107),Z1914,Z1914⟩,⟨Z2685,Z5783,Z2685,Z2685⟩,⟨Z3724,(R Z7097 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4039 u76 76),(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4839 u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z5293 u22 22),Z2198,Z2198⟩,⟨(R (R Z2904 u54 54) u64 64),Z6114,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4251 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R (R Z4936 u14 14) u22 22),Z1392,Z1392⟩,⟨Z2437,Z5500,Z2437,Z2437⟩,⟨(R Z3118 u128 128),(R Z6760 u4 4),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z647,(R Z4510 u100 100),Z647,Z647⟩,⟨(R u65 Z1704 65),(R (R Z5058 u22 22) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z5677 u100 100) u107 107),Z2620,Z2620⟩,⟨Z3515,(R Z6849 u4 4),Z3515,Z3515⟩⟩,⟨⟨Z864,Z4702,Z864,Z864⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5183 u84 84),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5802 u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,Z7198,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4098 u14 14),Z7809,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u22 22),(R (R Z4869 u76 76) u107 107),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2250,(R Z5310 u22 22),Z2250,Z2250⟩,⟨(R u57 Z2939 57),(R Z6534 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4358,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z4986 u14 14) u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5596 u32 32) u100 100),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6788 u4 4),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4590 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R Z5095 u84 84),Z1770,Z1770⟩,⟨Z2649,(R Z5697 u100 100),Z2649,Z2649⟩,⟨Z3575,(R Z6869 u4 4),Z3575,Z3575⟩⟩,⟨⟨Z938,(R (R Z4736 u14 14) u76 76),Z938,Z938⟩,⟨(R u71 Z2018 71),(R Z5220 u22 22),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),Z5831,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3826,(R Z7358 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,Z7548,(R u65 Z27 65)⟩,⟨(R u93 Z1054 93),(R (R Z4767 u76 76) u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,(R (R Z5255 u22 22) u100 100),Z2083,Z2083⟩,⟨Z2852,Z5854,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4154 u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4901 u76 76),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,Z5469,Z2295,Z2295⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6728 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z497,(R Z4450 u32 32),Z497,Z497⟩,⟨(R u93 Z1592 93),(R Z5017 u14 14),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2538 121),(R Z5630 u32 32),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3385,(R Z6811 u4 4),Z3385,Z3385⟩⟩,⟨⟨Z787,Z4638,Z787,Z787⟩,⟨Z1835,(R (R Z5136 u84 84) u100 100),Z1835,Z1835⟩,⟨Z2673,Z5765,Z2673,Z2673⟩,⟨Z3690,(R Z7043 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3998 u32 32) u76 76),Z7614,(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R Z4808 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5281 u22 22) u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2872,(R Z5978 u4 4),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4217 u22 22) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R (R Z4922 u14 14) u22 22),Z1372,Z1372⟩,⟨Z2404,Z5487,Z2404,Z2404⟩,⟨(R u121 Z3057 121),(R Z6746 u4 4),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4486 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1666 1),(R Z5042 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,(R Z5665 u100 100),Z2589,Z2589⟩,⟨Z3469,(R Z6835 u4 4),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),Z4675,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1954 102),(R Z5165 u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2697,Z5787,Z2697,Z2697⟩,⟨Z3738,(R Z7130 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4046 u76 76),(R Z7761 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4843 u76 76) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2208,(R Z5297 u22 22),Z2208,Z2208⟩,⟨Z2910,Z6258,Z2910,Z2910⟩⟩,⟨⟨Z387,Z4330,Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4959 u14 14),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2449 u107 107),Z5504,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R u126 Z3204 126),(R Z6766 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z689,Z4562,Z689,Z689⟩,⟨Z1726,(R (R (R Z5064 u22 22) u84 84) u107 107),Z1726,Z1726⟩,⟨Z2632,(R Z5681 u100 100),Z2632,Z2632⟩,⟨Z3524,(R Z6856 u4 4),Z3524,Z3524⟩⟩,⟨⟨Z897,Z4711,Z897,Z897⟩,⟨(R u7 Z1987 7),(R Z5189 u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2746,(R Z5811 u107 107),Z2746,Z2746⟩,⟨Z3786,(R Z7253 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z247,(R Z4106 u14 14),Z7815,Z247⟩,⟨Z1217,(R Z4876 u76 76),Z1217,Z1217⟩,⟨Z2254,(R Z5433 u32 32),Z2254,Z2254⟩,⟨(R u57 Z2946 57),Z6622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4366,Z436,Z436⟩,⟨Z1572,(R (R Z4990 u14 14) u32 32),Z1572,Z1572⟩,⟨Z2487,(R Z5610 u32 32),Z2487,Z2487⟩,⟨Z3317,(R Z6793 u4 4),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R Z4599 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1788,Z1788⟩,⟨Z2656,(R Z5701 u100 100),Z2656,Z2656⟩,⟨Z3610,(R Z6874 u4 4),Z3610,Z3610⟩⟩,⟨⟨Z958,(R (R Z4744 u14 14) u76 76),Z958,Z958⟩,⟨(R u71 Z2023 71),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2809 126),Z5835,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3830,(R Z7451 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7470,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R Z4749 u14 14) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2047,(R (R Z5243 u22 22) u32 32),Z2047,Z2047⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5840,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z287,(R Z4118 u14 14),Z7844,Z287⟩,⟨(R Z1229 u84 84),(R Z4885 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,(R Z5440 u32 32),Z2259,Z2259⟩,⟨(R u121 Z2952 121),Z6694,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4429 u32 32),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u93 Z1580 93),(R (R Z4996 u14 14) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5615 u32 32),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3337,(R Z6799 u4 4),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),(R Z4610 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5123 u32 32) u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2662,(R Z5706 u100 100),Z2662,Z2662⟩,⟨Z3633,(R Z6879 u4 4),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7578 u28 28),(R u65 Z32 65)⟩,⟨Z1072,(R (R Z4777 u22 22) u76 76),Z1072,Z1072⟩,⟨(R u57 Z2099 57),(R Z5270 u22 22),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2857,Z5860,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z324 71),(R Z4172 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R (R (R Z4908 u14 14) u32 32) u84 84),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5474 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3022 57),(R Z6734 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R Z4459 u32 32),Z515,Z515⟩,⟨Z1604,(R (R Z5023 u14 14) u107 107),Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R Z5639 u32 32),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3415,(R Z6816 u4 4),Z3415,Z3415⟩⟩,⟨⟨Z800,Z4647,Z800,Z800⟩,⟨(R Z1894 u38 38),(R Z5151 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2678,Z5771,Z2678,Z2678⟩,⟨Z3712,(R Z7085 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u76 76),Z7698,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z5286 u22 22),Z2177,Z2177⟩,⟨Z2877,(R Z5998 u4 4),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z344 7),(R Z4235 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,(R (R Z4929 u14 14) u22 22),Z1377,Z1377⟩,⟨Z2417,Z5492,Z2417,Z2417⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6752 u4 4),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4496 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1692 65),(R Z5049 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z5670 u100 100),Z2607,Z2607⟩,⟨Z3500,(R (R Z6841 u4 4) u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),Z4687,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1963 102),(R Z5173 u84 84),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5794 u107 107),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3759,Z7141,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4071 u14 14) u32 32),(R Z7766 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z4859 u76 76) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z5303 u22 22),Z2243,Z2243⟩,⟨Z2920,Z6366,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z401 1),Z4343,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1484 93),(R Z4965 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2454,(R (R (R Z5589 u32 32) u100 100) u107 107),Z2454,Z2454⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6777 u4 4),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4571,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1746,(R (R Z5069 u22 22) u84 84),Z1746,Z1746⟩,⟨Z2642,(R Z5689 u100 100),Z2642,Z2642⟩,⟨Z3563,(R Z6861 u4 4),Z3563,Z3563⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4719,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z5212 u22 22),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z5818,Z2758,Z2758⟩,⟨Z3805,Z7283,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7497,(R u65 Z20 65)⟩,⟨Z977,(R (R (R Z4756 u76 76) u84 84) u100 100),Z977,Z977⟩,⟨(R u102 Z2059 102),(R (R Z5248 u22 22) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2830,Z5845,Z2830,Z2830⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4124 u22 22) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1233 u84 84),(R Z4890 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2280,(R Z5450 u100 100),Z2280,Z2280⟩,⟨(R u121 Z2957 121),(R Z6713 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4435 u32 32) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1584,(R (R Z5000 u14 14) u100 100),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R (R Z5619 u32 32) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3373,(R Z6803 u4 4),Z3373,Z3373⟩⟩,⟨⟨Z754,(R Z4618 u107 107),Z754,Z754⟩,⟨Z1821,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1821,Z1821⟩,⟨Z2666,(R Z5755 u107 107),Z2666,Z2666⟩,⟨Z3649,Z6920,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z4782 u22 22) u76 76),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5274 u22 22),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2862,Z5869,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z328 71),(R Z4183 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R (R Z4913 u14 14) u84 84),Z1361,Z1361⟩,⟨Z2336,(R Z5478 u107 107),Z2336,Z2336⟩,⟨(R u57 Z3032 57),(R Z6739 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4467 u32 32),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1649,(R Z5032 u14 14),Z1649,Z1649⟩,⟨Z2560,(R Z5645 u32 32),Z2560,Z2560⟩,⟨Z3433,(R Z6825 u4 4),Z3433,Z3433⟩⟩,⟨⟨Z808,Z4655,Z808,Z808⟩,⟨(R u102 Z1902 102),(R (R Z5157 u84 84) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2682,Z5776,Z2682,Z2682⟩,⟨Z3718,Z7090,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,(R Z4031 u76 76),(R Z7750 u28 28),Z87⟩,⟨(R u7 Z1143 7),(R (R Z4834 u32 32) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),(R Z5290 u22 22),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2897,(R Z6018 u4 4),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z364 71),(R Z4243 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,(R (R Z4933 u14 14) u22 22),Z1389,Z1389⟩,⟨Z2430,Z5497,Z2430,Z2430⟩,⟨Z3106,(R Z6757 u4 4),Z3106,Z3106⟩⟩,⟨⟨(R u93 Z635 93),(R Z4505 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1700 65),(R Z5054 u14 14),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,(R (R Z5674 u100 100) u107 107),Z2612,Z2612⟩,⟨Z3509,(R (R Z6845 u4 4) u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z854 65),Z4698,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5180 u84 84),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2731,(R Z5799 u107 107),Z2731,Z2731⟩,⟨Z3775,Z7175,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4086 u14 14) u107 107),Z7799,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1189,(R Z4865 u76 76),Z1189,Z1189⟩,⟨Z2247,(R Z5307 u22 22),Z2247,Z2247⟩,⟨(R Z2928 u128 128),(R Z6410 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4352,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z4983 u14 14) u32 32),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2472,(R (R Z5593 u32 32) u100 100),Z2472,Z2472⟩,⟨Z3254,(R (R Z6783 u4 4) u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z714 7),Z4582,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R (R Z5089 u32 32) u84 84),Z1758,Z1758⟩,⟨Z2646,(R Z5694 u100 100),Z2646,Z2646⟩,⟨Z3570,(R Z6866 u4 4),Z3570,Z3570⟩⟩,⟨⟨Z922,Z4731,Z922,Z922⟩,⟨(R u71 Z2012 71),(R Z5216 u22 22),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2769 u125 125),Z5822,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3823,Z7290,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7528 u28 28),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4764 u76 76) u84 84),Z1023,Z1023⟩,⟨(R u102 Z2072 102),(R (R Z5252 u22 22) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2849,Z5850,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4142 u84 84) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4895 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5464 u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6724 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4445 u32 32),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,(R Z5014 u14 14),Z1589,Z1589⟩,⟨(R u57 Z2518 57),(R Z5626 u32 32),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3380,(R Z6807 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4631,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1829,(R (R Z5133 u84 84) u100 100),Z1829,Z1829⟩,⟨Z2670,Z5762,Z2670,Z2670⟩,⟨Z3663,(R Z6997 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3978 u76 76) u84 84),(R Z7595 u28 28),(R u1 Z44 1)⟩,⟨Z1118,(R (R Z4804 u76 76) u107 107),Z1118,Z1118⟩,⟨Z2151,(R (R Z5278 u22 22) u107 107),Z2151,Z2151⟩,⟨Z2866,(R Z5958 u4 4),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4203 u22 22) u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R (R Z4917 u14 14) u84 84),Z1368,Z1368⟩,⟨(R (R Z2346 u110 110) u125 125),Z5482,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u121 Z3046 121),(R Z6743 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z550,(R (R Z4479 u100 100) u107 107),Z550,Z550⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5036 u14 14),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2584 u58 58),(R Z5651 u32 32),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3443,(R Z6832 u4 4),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),Z4667,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,(R (R Z5161 u84 84) u107 107),Z1923,Z1923⟩,⟨Z2686,Z5784,Z2686,Z2686⟩,⟨Z3733,Z7103,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u76 76),(R Z7755 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,(R Z5294 u22 22),Z2202,Z2202⟩,⟨Z2905,(R Z6130 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z368 71),(R Z4318 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,(R (R Z4953 u14 14) u32 32),Z1393,Z1393⟩,⟨Z2441,Z5501,Z2441,Z2441⟩,⟨(R Z3119 u128 128),(R Z6761 u4 4),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z679,(R Z4554 u107 107),Z679,Z679⟩,⟨Z1706,(R (R (R Z5060 u22 22) u32 32) u84 84),Z1706,Z1706⟩,⟨Z2623,(R (R Z5678 u100 100) u107 107),Z2623,Z2623⟩,⟨Z3519,(R Z6851 u4 4),Z3519,Z3519⟩⟩,⟨⟨(R u26 Z873 26),Z4703,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1981 7),(R Z5184 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5806 u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,Z7206,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4099 u14 14),Z7810,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4871 u76 76) u107 107),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2251,(R Z5311 u22 22),Z2251,Z2251⟩,⟨(R u57 Z2940 57),(R Z6554 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4360,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4987 u14 14) u32 32),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2479 u64 64),(R (R Z5597 u32 32) u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6789 u4 4),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4594 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R Z5096 u84 84),Z1771,Z1771⟩,⟨Z2651,(R Z5698 u100 100),Z2651,Z2651⟩,⟨Z3579,(R Z6870 u4 4),Z3579,Z3579⟩⟩,⟨⟨Z940,(R (R (R Z4738 u14 14) u32 32) u76 76),Z940,Z940⟩,⟨(R u71 Z2019 71),(R Z5221 u22 22),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),Z5832,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3827,Z7402,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,Z7550,(R u65 Z28 65)⟩,⟨(R u93 Z1058 93),(R (R Z4769 u22 22) u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2086 57),(R (R Z5256 u22 22) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2853,Z5855,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4902 u76 76),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2306,Z5470,Z2306,Z2306⟩,⟨Z3018,(R Z6729 u4 4),Z3018,Z3018⟩⟩,⟨⟨Z499,(R Z4451 u32 32),Z499,Z499⟩,⟨(R u93 Z1594 93),(R Z5018 u14 14),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2541 121),(R Z5631 u32 32),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3386,(R Z6812 u4 4),Z3386,Z3386⟩⟩,⟨⟨Z788,Z4642,Z788,Z788⟩,⟨(R Z1840 u4 4),(R (R Z5137 u84 84) u100 100),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2674,Z5766,Z2674,Z2674⟩,⟨Z3696,Z7049,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4002 u76 76) u100 100),Z7626,(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R Z4809 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5282 u22 22) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2873,(R Z5982 u4 4),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4218 u22 22) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R (R (R Z4924 u14 14) u22 22) u32 32),Z1373,Z1373⟩,⟨Z2407,Z5488,Z2407,Z2407⟩,⟨(R u121 Z3059 121),(R Z6747 u4 4),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4490 u100 100),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u1 Z1672 1),(R Z5043 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,(R Z5666 u100 100),Z2598,Z2598⟩,⟨Z3470,(R Z6836 u4 4),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z828 1),Z4676,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1956 102),(R Z5168 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2703,Z5788,Z2703,Z2703⟩,⟨Z3739,(R Z7132 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4054 u14 14) u22 22),(R Z7762 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z4845 u76 76) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,(R Z5299 u22 22),Z2209,Z2209⟩,⟨Z2911,Z6270,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z389 1),(R Z4334 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4960 u14 14),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2450 u107 107),Z5505,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z6769 u4 4) u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4563,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1734 u38 38),(R (R Z5065 u22 22) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2633,(R Z5683 u100 100),Z2633,Z2633⟩,⟨Z3545,(R Z6857 u4 4),Z3545,Z3545⟩⟩,⟨⟨Z909,Z4714,Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z5190 u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2748,(R Z5812 u107 107),Z2748,Z2748⟩,⟨Z3787,(R Z7254 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4107 u14 14),Z7823,(R (R Z268 u14 14) u22 22)⟩,⟨Z1222,(R Z4879 u76 76),Z1222,Z1222⟩,⟨Z2255,(R (R Z5434 u32 32) u107 107),Z2255,Z2255⟩,⟨(R u57 Z2947 57),Z6646,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R (R Z4421 u32 32) u100 100),Z440,Z440⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z4992 u14 14) u100 100),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2489,(R Z5611 u32 32),Z2489,Z2489⟩,⟨Z3319,(R Z6794 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R Z4602 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R (R Z5117 u32 32) u84 84),Z1791,Z1791⟩,⟨Z2657,(R Z5702 u100 100),Z2657,Z2657⟩,⟨Z3611,(R Z6875 u4 4),Z3611,Z3611⟩⟩,⟨⟨Z961,(R (R Z4745 u14 14) u76 76),Z961,Z961⟩,⟨Z2030,(R (R Z5239 u22 22) u32 32),Z2030,Z2030⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5836,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3831,Z7463,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7472,(R u1 Z16 1)⟩,⟨Z969,(R (R Z4750 u14 14) u76 76),Z969,Z969⟩,⟨(R Z2052 u38 38),(R (R Z5244 u22 22) u32 32),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2825,Z5841,Z2825,Z2825⟩⟩,⟨⟨(R u102 Z288 102),(R Z4119 u14 14),Z7847,(R u102 Z288 102)⟩,⟨(R Z1230 u84 84),(R Z4887 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2260,(R Z5444 u100 100),Z2260,Z2260⟩,⟨(R u121 Z2953 121),Z6702,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,(R Z4431 u32 32),Z473,Z473⟩,⟨(R u93 Z1581 93),(R (R Z4997 u14 14) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2505 u128 128),(R Z5616 u32 32),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3339,(R Z6800 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R Z4611 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R (R Z5124 u32 32) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,(R Z5707 u100 100),Z2663,Z2663⟩,⟨Z3635,(R Z6880 u4 4),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z4778 u22 22) u76 76),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z5271 u22 22),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2858,Z5864,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z325 71),(R Z4178 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1353,(R (R (R Z4909 u14 14) u84 84) u100 100),Z1353,Z1353⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5475 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3029 57),(R Z6735 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,(R Z4462 u32 32),Z519,Z519⟩,⟨Z1637,(R (R Z5025 u14 14) u107 107),Z1637,Z1637⟩,⟨(R u121 Z2550 121),(R Z5640 u32 32),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3424,(R Z6817 u4 4),Z3424,Z3424⟩⟩,⟨⟨Z804,Z4649,Z804,Z804⟩,⟨(R u102 Z1898 102),(R Z5154 u84 84),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2679,Z5772,Z2679,Z2679⟩,⟨Z3713,Z7086,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u76 76),(R Z7737 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z4828 u32 32) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u110 110),(R Z5287 u22 22),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2878,(R Z6002 u4 4),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R Z4238 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R (R Z4930 u14 14) u22 22),Z1378,Z1378⟩,⟨Z2426,Z5493,Z2426,Z2426⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6753 u4 4),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4498 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),(R Z5051 u14 14),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z5671 u100 100),Z2608,Z2608⟩,⟨Z3501,(R (R Z6842 u4 4) u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),Z4691,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1966 102),(R Z5175 u84 84),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5795 u107 107),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3760,Z7164,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4072 u14 14) u32 32),(R Z7768 u28 28),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R Z4861 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,(R Z5304 u22 22),Z2244,Z2244⟩,⟨Z2923,Z6390,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z402 1),Z4346,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1485 93),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2459,(R (R Z5590 u32 32) u100 100),Z2459,Z2459⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6779 u4 4),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4574,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1755 102),(R (R Z5070 u22 22) u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2643,(R Z5691 u100 100),Z2643,Z2643⟩,⟨Z3564,(R Z6863 u4 4),Z3564,Z3564⟩⟩,⟨⟨(R Z915 u90 90),Z4722,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5213 u22 22) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z5819,Z2761,Z2761⟩,⟨Z3806,Z7285,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7515,(R u65 Z21 65)⟩,⟨Z983,(R (R Z4758 u76 76) u84 84),Z983,Z983⟩,⟨Z2064,(R (R (R Z5249 u22 22) u100 100) u107 107),Z2064,Z2064⟩,⟨Z2836,Z5846,Z2836,Z2836⟩⟩,⟨⟨(R u102 Z292 102),(R Z4130 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1234 u84 84),(R Z4891 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5451 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),(R Z6718 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4439 u32 32),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1585,(R (R Z5001 u14 14) u100 100),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R (R Z5621 u32 32) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3375,(R Z6804 u4 4),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4623,Z758,Z758⟩,⟨Z1823,(R (R Z5130 u84 84) u100 100),Z1823,Z1823⟩,⟨Z2667,(R Z5757 u107 107),Z2667,Z2667⟩,⟨Z3651,Z6931,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3939 u107 107),(R Z7592 u28 28),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z4783 u22 22) u76 76),Z1112,Z1112⟩,⟨(R u121 Z2128 121),(R Z5275 u22 22),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2863,Z5870,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),(R Z4187 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R (R Z4914 u14 14) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5479 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u57 Z3033 57),(R Z6740 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4474 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1653 u94 94),(R Z5033 u14 14),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2570,(R Z5647 u32 32),Z2570,Z2570⟩,⟨Z3434,(R Z6827 u4 4),Z3434,Z3434⟩⟩,⟨⟨(R Z809 u76 76),Z4658,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1903 102),(R (R Z5158 u84 84) u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2683,Z5777,Z2683,Z2683⟩,⟨Z3719,Z7091,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,(R Z4032 u76 76),(R Z7751 u28 28),Z88⟩,⟨(R u7 Z1145 7),(R (R Z4835 u32 32) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z5291 u22 22),Z2194,Z2194⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6022 u4 4),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4247 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1390,(R (R Z4934 u14 14) u22 22),Z1390,Z1390⟩,⟨Z2431,Z5498,Z2431,Z2431⟩,⟨Z3107,(R Z6758 u4 4),Z3107,Z3107⟩⟩,⟨⟨(R u93 Z641 93),(R Z4506 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1701 65),(R Z5055 u14 14),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R (R Z5675 u100 100) u107 107),Z2613,Z2613⟩,⟨Z3510,(R (R Z6846 u4 4) u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z856 65),Z4699,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5181 u84 84),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2735,(R Z5800 u107 107),Z2735,Z2735⟩,⟨Z3776,Z7189,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4094 u14 14),Z7801,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R Z4866 u76 76),Z1201,Z1201⟩,⟨Z2248,(R Z5308 u22 22),Z2248,Z2248⟩,⟨(R Z2929 u128 128),Z6442,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z4984 u14 14) u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5594 u32 32) u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3256,(R Z6785 u4 4),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R (R Z5090 u84 84) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2647,(R Z5695 u100 100),Z2647,Z2647⟩,⟨Z3572,(R Z6867 u4 4),Z3572,Z3572⟩⟩,⟨⟨Z926,(R (R (R Z4733 u14 14) u76 76) u84 84),Z926,Z926⟩,⟨(R u71 Z2013 71),(R Z5218 u22 22),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2770 u125 125),Z5827,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3824,Z7294,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7529 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4765 u76 76) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2076,(R (R Z5253 u22 22) u100 100),Z2076,Z2076⟩,⟨Z2850,Z5851,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4144 u84 84) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z4896 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5467,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6726 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R Z4446 u32 32),Z493,Z493⟩,⟨(R u93 Z1590 93),(R Z5015 u14 14),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2525 57),(R Z5628 u32 32),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3382,(R (R Z6808 u4 4) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),Z4634,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1830,(R (R Z5134 u84 84) u100 100),Z1830,Z1830⟩,⟨Z2671,Z5763,Z2671,Z2671⟩,⟨Z3665,Z7029,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3982 u22 22) u76 76),(R Z7596 u28 28),(R u1 Z45 1)⟩,⟨Z1121,(R Z4806 u76 76),Z1121,Z1121⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5279 u22 22) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2868,(R Z5962 u4 4),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4206 u22 22) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R (R Z4918 u14 14) u84 84),Z1369,Z1369⟩,⟨Z2401,Z5484,Z2401,Z2401⟩,⟨(R u121 Z3048 121),(R Z6744 u4 4),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z553,(R (R Z4480 u100 100) u107 107),Z553,Z553⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5037 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5652 u32 32),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3446,(R Z6833 u4 4),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),Z4670,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1951 102),(R (R Z5162 u84 84) u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2693,Z5785,Z2693,Z2693⟩,⟨Z3735,Z7124,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4043 u76 76),(R Z7757 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4841 u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z5295 u22 22),Z2204,Z2204⟩,⟨Z2907,(R Z6194 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z369 71),(R Z4319 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1427,(R (R Z4954 u14 14) u100 100),Z1427,Z1427⟩,⟨Z2443,Z5502,Z2443,Z2443⟩,⟨(R Z3120 u128 128),(R Z6762 u4 4),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z680,Z4560,Z680,Z680⟩,⟨Z1712,(R (R (R Z5061 u22 22) u84 84) u100 100),Z1712,Z1712⟩,⟨Z2626,(R (R Z5679 u100 100) u107 107),Z2626,Z2626⟩,⟨Z3521,(R Z6852 u4 4),Z3521,Z3521⟩⟩,⟨⟨(R u26 Z879 26),Z4704,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1984 7),(R Z5185 u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5808 u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,Z7212,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4103 u14 14),Z7812,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z4874 u76 76) u107 107),Z1210,Z1210⟩,⟨Z2252,(R Z5312 u22 22),Z2252,Z2252⟩,⟨(R u57 Z2941 57),(R Z6562 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z4988 u14 14) u32 32),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5608 u32 32) u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6790 u4 4),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4595 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z5099 u84 84),Z1773,Z1773⟩,⟨Z2652,(R Z5699 u100 100),Z2652,Z2652⟩,⟨Z3608,(R Z6871 u4 4),Z3608,Z3608⟩⟩,⟨⟨Z943,(R (R (R Z4739 u14 14) u76 76) u100 100),Z943,Z943⟩,⟨(R u71 Z2021 71),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z5833,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3828,Z7408,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,Z7558,(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),(R (R Z5257 u22 22) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2854,Z5857,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z320 71),(R Z4167 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z4903 u76 76),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2310,Z5471,Z2310,Z2310⟩,⟨(R u57 Z3019 57),(R Z6730 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z500,(R Z4453 u32 32),Z500,Z500⟩,⟨(R u93 Z1595 93),(R Z5019 u14 14),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2542 121),(R Z5634 u32 32),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3388,(R Z6813 u4 4),Z3388,Z3388⟩⟩,⟨⟨Z794,Z4643,Z794,Z794⟩,⟨(R Z1843 u4 4),(R (R Z5148 u84 84) u107 107),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2675,Z5767,Z2675,Z2675⟩,⟨Z3707,Z7051,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4010 u76 76),Z7627,(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R Z4810 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R (R Z5283 u22 22) u107 107),Z2164,Z2164⟩,⟨Z2874,(R Z5986 u4 4),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4220 u22 22) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1374,(R (R (R Z4925 u14 14) u22 22) u100 100),Z1374,Z1374⟩,⟨Z2411,Z5489,Z2411,Z2411⟩,⟨(R Z3069 u107 107),(R Z6749 u4 4),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4492 u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u1 Z1674 1),(R Z5044 u14 14),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2599,(R Z5667 u100 100),Z2599,Z2599⟩,⟨Z3471,(R Z6837 u4 4),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),Z4679,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1957 102),(R Z5169 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2713 u100 100),(R Z5790 u107 107),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3752,(R Z7133 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4056 u14 14) u22 22),(R Z7763 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z4846 u76 76) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z5300 u22 22),Z2210,Z2210⟩,⟨Z2914,Z6334,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),(R Z4335 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4962 u14 14),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2451,Z5506,Z2451,Z2451⟩,⟨Z3211,(R Z6771 u4 4),Z3211,Z3211⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4564,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1735 u38 38),(R (R Z5066 u22 22) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2634,(R Z5685 u100 100),Z2634,Z2634⟩,⟨Z3546,(R Z6858 u4 4),Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4715,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5191 u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2749,(R Z5815 u107 107),Z2749,Z2749⟩,⟨Z3789,(R Z7255 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4110 u14 14),Z7825,(R (R Z269 u14 14) u38 38)⟩,⟨Z1223,(R Z4881 u76 76),Z1223,Z1223⟩,⟨Z2256,(R Z5437 u32 32),Z2256,Z2256⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6674,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4422 u32 32) u100 100),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R Z1575 u29 29) u32 32),(R (R (R Z4993 u14 14) u100 100) u107 107),(R (R Z1575 u29 29) u32 32),(R (R Z1575 u29 29) u32 32)⟩,⟨Z2498,(R Z5612 u32 32),Z2498,Z2498⟩,⟨Z3321,(R Z6795 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R Z4603 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5119 u32 32) u84 84),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2659,(R Z5703 u100 100),Z2659,Z2659⟩,⟨Z3612,(R Z6876 u4 4),Z3612,Z3612⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4746 u14 14) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2035,(R (R Z5240 u22 22) u32 32),Z2035,Z2035⟩,⟨(R u126 Z2813 126),Z5837,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,Z7464,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7481,(R u1 Z18 1)⟩,⟨Z971,(R (R (R Z4751 u22 22) u76 76) u84 84),Z971,Z971⟩,⟨(R Z2053 u38 38),(R (R Z5245 u22 22) u32 32),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2826,Z5842,Z2826,Z2826⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4122 u22 22) u84 84),Z7849,(R u102 Z289 102)⟩,⟨(R Z1231 u84 84),(R Z4888 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2261,(R (R Z5445 u100 100) u107 107),Z2261,Z2261⟩,⟨(R u121 Z2955 121),Z6706,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R Z4432 u32 32),Z484,Z484⟩,⟨(R u93 Z1582 93),(R (R Z4998 u14 14) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z5617 u32 32) u107 107),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3341,(R Z6801 u4 4),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R Z4612 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R (R Z5126 u32 32) u84 84),Z1819,Z1819⟩,⟨Z2664,(R Z5753 u107 107),Z2664,Z2664⟩,⟨Z3641,(R Z6881 u4 4),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R Z7589 u28 28),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z4780 u22 22) u76 76),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z5272 u22 22),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,Z5866,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z326 71),(R Z4180 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R (R Z4911 u14 14) u84 84),Z1355,Z1355⟩,⟨(R Z2321 u61 61),(R Z5476 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3030 57),(R Z6737 u4 4),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4463 u32 32),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1638,(R (R Z5027 u14 14) u107 107),Z1638,Z1638⟩,⟨(R u121 Z2551 121),(R Z5641 u32 32),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3425,(R Z6818 u4 4),Z3425,Z3425⟩⟩,⟨⟨(R Z805 u76 76),Z4650,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 Z1899 102),(R Z5155 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2680,Z5773,Z2680,Z2680⟩,⟨Z3715,Z7087,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u76 76),(R Z7739 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u110 110),(R Z5288 u22 22),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2884,(R Z6010 u4 4),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z362 71),(R Z4239 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R (R Z4931 u14 14) u22 22),Z1379,Z1379⟩,⟨Z2427,Z5495,Z2427,Z2427⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6754 u4 4) u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z629,(R Z4502 u100 100),Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z5052 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,(R (R Z5672 u100 100) u107 107),Z2610,Z2610⟩,⟨Z3503,(R (R Z6843 u4 4) u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),Z4695,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1969 102),(R Z5176 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5796 u107 107),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3762,Z7165,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4074 u14 14) u100 100),Z7790,Z194⟩,⟨(R u71 Z1175 71),(R Z4862 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R Z5305 u22 22),Z2245,Z2245⟩,⟨(R Z2925 u128 128),Z6394,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4347,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1487 93),(R (R Z4981 u14 14) u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2461,(R (R Z5591 u32 32) u100 100),Z2461,Z2461⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6780 u4 4),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4575,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1756 102),(R (R Z5071 u22 22) u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2644,(R Z5692 u100 100),Z2644,Z2644⟩,⟨Z3568,(R Z6864 u4 4),Z3568,Z3568⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4723,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5214 u22 22),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2766 u125 125),Z5820,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3808,Z7286,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7520,(R u65 Z22 65)⟩,⟨(R Z992 u28 28),(R (R Z4761 u76 76) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z2070 102),(R (R Z5250 u22 22) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2839,Z5848,Z2839,Z2839⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4138 u32 32) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,(R Z4892 u76 76),Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5452 u100 100),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z2962 121),(R (R Z6721 u4 4) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4442 u32 32),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1586,(R (R Z5012 u14 14) u107 107),Z1586,Z1586⟩,⟨(R u57 Z2515 57),(R (R Z5623 u32 32) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3376,(R Z6805 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4627,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1824,(R (R Z5131 u84 84) u100 100),Z1824,Z1824⟩,⟨Z2668,(R Z5758 u107 107),Z2668,Z2668⟩,⟨Z3652,Z6956,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R Z7593 u28 28),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z4800 u32 32) u76 76),Z1114,Z1114⟩,⟨(R Z2131 u107 107),(R Z5276 u22 22),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2864,Z5871,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),(R Z4194 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R Z4915 u14 14) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5480 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u57 Z3034 57),(R Z6741 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4477 u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5034 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5648 u32 32),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3437,(R (R Z6829 u4 4) u28 28),Z3437,Z3437⟩⟩,⟨⟨Z811,Z4662,Z811,Z811⟩,⟨(R u102 Z1905 102),(R (R Z5159 u84 84) u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2684,Z5780,Z2684,Z2684⟩,⟨Z3722,Z7093,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4038 u76 76),(R Z7752 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4836 u32 32) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z5292 u22 22),Z2196,Z2196⟩,⟨(R (R Z2900 u54 54) u64 64),Z6038,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4248 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R (R Z4935 u14 14) u22 22),Z1391,Z1391⟩,⟨Z2435,Z5499,Z2435,Z2435⟩,⟨Z3117,(R Z6759 u4 4),Z3117,Z3117⟩⟩,⟨⟨(R u93 Z644 93),(R Z4508 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1703 65),(R Z5056 u14 14),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R Z5676 u100 100) u107 107),Z2619,Z2619⟩,⟨Z3512,(R (R Z6847 u4 4) u28 28),Z3512,Z3512⟩⟩,⟨⟨Z859,Z4700,Z859,Z859⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5182 u84 84),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2738,(R Z5801 u107 107),Z2738,Z2738⟩,⟨Z3778,Z7195,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4097 u14 14),Z7808,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4868 u76 76) u107 107),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2249,(R Z5309 u22 22),Z2249,Z2249⟩,⟨(R Z2930 u128 128),Z6526,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z4985 u14 14) u32 32),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5595 u32 32) u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3257,(R Z6786 u4 4),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),Z4587,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,(R Z5092 u84 84),Z1767,Z1767⟩,⟨Z2648,(R Z5696 u100 100),Z2648,Z2648⟩,⟨Z3574,(R Z6868 u4 4),Z3574,Z3574⟩⟩,⟨⟨Z928,(R (R (R Z4734 u14 14) u22 22) u76 76),Z928,Z928⟩,⟨(R u71 Z2016 71),(R Z5219 u22 22),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2771 u125 125),Z5830,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3825,(R Z7322 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,Z7544,(R u65 Z26 65)⟩,⟨(R u93 Z1051 93),(R (R Z4766 u76 76) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2081 u100 100),(R (R Z5254 u22 22) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2851,Z5852,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z317 7),(R Z4150 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z4899 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5468,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6727 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z496,(R Z4447 u32 32),Z496,Z496⟩,⟨(R u93 Z1591 93),(R Z5016 u14 14),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2535 121),(R Z5629 u32 32),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3384,(R Z6810 u4 4),Z3384,Z3384⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4635,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1832,(R (R Z5135 u84 84) u100 100),Z1832,Z1832⟩,⟨Z2672,Z5764,Z2672,Z2672⟩,⟨Z3668,Z7039,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u76 76),Z7613,(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z4807 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5280 u22 22) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2869,(R Z5974 u4 4),Z2869,Z2869⟩⟩,⟨⟨Z334,(R Z4213 u22 22),Z334,Z334⟩,⟨Z1370,(R (R Z4919 u14 14) u84 84),Z1370,Z1370⟩,⟨Z2402,Z5486,Z2402,Z2402⟩,⟨(R u121 Z3055 121),(R Z6745 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z559,(R Z4482 u100 100),Z559,Z559⟩,⟨(R u1 Z1663 1),(R Z5038 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5663 u100 100) u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3447,(R Z6834 u4 4),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),Z4671,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1953 102),(R (R Z5163 u84 84) u107 107),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2694,Z5786,Z2694,Z2694⟩,⟨Z3737,(R Z7129 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4044 u76 76),(R Z7759 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4842 u76 76) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5296 u22 22),Z2207,Z2207⟩,⟨Z2908,Z6246,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z370 71),(R Z4322 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4956 u14 14),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2448 u107 107),Z5503,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R Z3123 u128 128),(R Z6763 u4 4),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z683,Z4561,Z683,Z683⟩,⟨Z1720,(R (R Z5063 u22 22) u84 84),Z1720,Z1720⟩,⟨Z2629,(R Z5680 u100 100),Z2629,Z2629⟩,⟨Z3522,(R Z6854 u4 4),Z3522,Z3522⟩⟩,⟨⟨(R u26 Z884 26),Z4707,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1986 7),(R Z5187 u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5809 u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3784,(R Z7217 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4104 u14 14),Z7813,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R (R Z4875 u76 76) u107 107),Z1212,Z1212⟩,⟨Z2253,(R (R Z5431 u32 32) u100 100),Z2253,Z2253⟩,⟨(R u57 Z2945 57),Z6594,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1571,(R (R Z4989 u14 14) u32 32),Z1571,Z1571⟩,⟨Z2485,(R Z5609 u32 32),Z2485,Z2485⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6791 u4 4),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4598 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,(R Z5101 u84 84),Z1779,Z1779⟩,⟨Z2655,(R Z5700 u100 100),Z2655,Z2655⟩,⟨Z3609,(R Z6872 u4 4),Z3609,Z3609⟩⟩,⟨⟨Z954,(R (R Z4743 u14 14) u76 76),Z954,Z954⟩,⟨(R u71 Z2022 71),(R (R Z5237 u22 22) u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2807 126),Z5834,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3829,(R Z7413 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,Z7559,(R u65 Z30 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2093 57),(R (R Z5268 u22 22) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2855,Z5858,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z321 71),(R Z4168 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5472,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3020 57),(R Z6731 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,(R Z4455 u32 32),Z503,Z503⟩,⟨Z1597,(R Z5020 u14 14),Z1597,Z1597⟩,⟨(R u121 Z2544 121),(R Z5636 u32 32),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3390,(R Z6814 u4 4),Z3390,Z3390⟩⟩,⟨⟨Z798,Z4644,Z798,Z798⟩,⟨Z1871,(R Z5149 u84 84),Z1871,Z1871⟩,⟨Z2676,Z5768,Z2676,Z2676⟩,⟨Z3708,Z7077,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4014 u76 76) u107 107),(R Z7648 u28 28),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R Z4811 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,(R (R Z5284 u22 22) u107 107),Z2166,Z2166⟩,⟨Z2875,(R (R Z5990 u4 4) u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z342 7),(R Z4225 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R (R Z4927 u14 14) u22 22),Z1375,Z1375⟩,⟨Z2413,Z5490,Z2413,Z2413⟩,⟨Z3071,(R Z6750 u4 4),Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4494 u100 100),Z599,Z599⟩,⟨(R u1 Z1675 1),(R Z5046 u14 14),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2602,(R Z5668 u100 100),Z2602,Z2602⟩,⟨Z3472,(R (R Z6839 u4 4) u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),Z4683,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1960 102),(R Z5170 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2714 u84 84),(R Z5792 u107 107),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3756,(R Z7134 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4062 u14 14),(R Z7764 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z4847 u76 76) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R Z5301 u22 22),Z2212,Z2212⟩,⟨Z2916,Z6342,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z396 1),Z4338,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4963 u14 14),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2452 u107 107),Z5507,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3230,(R Z6772 u4 4),Z3230,Z3230⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4567,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u102 Z1743 102),(R (R Z5067 u22 22) u84 84),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2635,(R Z5686 u100 100),Z2635,Z2635⟩,⟨Z3547,(R Z6859 u4 4),Z3547,Z3547⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4716,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5209 u22 22) u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2755,(R Z5816 u107 107),Z2755,Z2755⟩,⟨Z3801,Z7270,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z4114 u14 14),Z7827,(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1224,(R Z4882 u76 76),Z1224,Z1224⟩,⟨Z2257,(R Z5438 u32 32),Z2257,Z2257⟩,⟨(R u121 Z2949 121),Z6682,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4423 u32 32) u100 100),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z4994 u14 14) u100 100),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5613 u32 32),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3326,(R (R Z6796 u4 4) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),(R Z4604 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),(R (R Z5120 u32 32) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2660,(R Z5704 u100 100),Z2660,Z2660⟩,⟨Z3613,(R Z6877 u4 4),Z3613,Z3613⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4747 u14 14) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2036,(R (R Z5241 u22 22) u32 32),Z2036,Z2036⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5838,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3835,Z7465,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32246 ok32246)
