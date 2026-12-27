import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s21483 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455917625396) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 7969930285327948841008) (lf 55528894275589) (lf 55528894275589)) (lf 972888033719779464) (lf 1080995317913600174)) (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (lf 103915460010125) (lf 132506252353737) (lf 3227907)) (node (node (lf 963870386017198226) (lf 107761266884616) (lf 963870386017198226) (lf 963870386017198226)) (lf 103366241173668) (lf 1117015867454455960) (lf 3277139)) (node (node (lf 2214846487) (lf 107762206408726) (lf 2214846487) (lf 2214846487)) (lf 13624713411) (lf 15772442787) (lf 123155503644696))) (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 122058944790596) (lf 125906229502117) (lf 125906229502117)) (lf 1053962173398212802) (lf 1153054011597390000)) (node (node (lf 1204243) (lf 1785946) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 48934106587207) (lf 3162383)) (node (node (lf 88520954929289) (lf 7969930263337716285448) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220161174) (lf 794715) (lf 3482023)) (node (node (lf 14966579351) (lf 104464342564896) (lf 14966579351) (lf 14966579351)) (lf 13490495621) (lf 13208400242012121219110) (lf 123155772080156))) (node (node (node (lf 1188989885118226436) (lf 109964048269376) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879637129) (lf 1818718) (lf 11879637129) (lf 11879637129)) (lf 5436465227) (lf 7986798679)) (node (node (lf 1220629) (lf 1917034) (lf 1220629) (lf 1220629)) (lf 16174686383) (lf 9076798002144061571270) (lf 3195179)) (node (node (lf 87421711769747) (lf 7674638245168773726220) (lf 87421711769747) (lf 87421711769747)) (lf 4362592311) (lf 1004422578034032798) (lf 85772107743256)) (node (node (lf 88521223381137) (lf 1343524) (lf 88521223381137) (lf 88521223381137)) (lf 127008023044291) (lf 131407411962027) (lf 7084360466799689891884))) (node (node (node (lf 11610988677) (lf 128655746220096) (lf 11610988677) (lf 11610988677)) (node (lf 95669055742114) (lf 130855172161606) (lf 95669055742114) (lf 95669055742114)) (lf 8781650092566125297862) (lf 17181909238)) (node (node (lf 810733705035423876) (lf 136354743648356) (lf 810733705035423876) (lf 810733705035423876)) (lf 3557187619) (lf 66526426767385) (lf 3440955)) (node (node (lf 2214830101) (lf 84672327663636) (lf 2214830101) (lf 2214830101)) (lf 106115691421857) (lf 1153045214564843680) (lf 105563317338136)) (node (node (lf 2617548835) (lf 118758665027626) (lf 2617548835) (lf 2617548835)) (lf 48933166948361) (lf 1941677) (lf 136350985551916)))) (node (node (node (node (lf 1335429) (lf 1474612) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 107764890763326) (lf 11611185315) (lf 11611185315)) (lf 1486237360290619458) (lf 62129856716849)) (node (node (lf 5436219409) (lf 123159664394326) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 8855446076609906933904) (lf 3482023)) (node (node (lf 18143619768341) (lf 118756383326216) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 6107586587) (lf 3391845)) (node (node (lf 6375596059) (lf 130851950936086) (lf 6375596059) (lf 6375596059)) (lf 14161600707) (lf 195719848542244) (lf 128653061865496))) (node (node (node (lf 10000343173) (lf 131953610063926) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 118760544075846) (lf 1368103) (lf 1368103)) (lf 15906463941) (lf 1666396739890462770)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 122610110881991) (lf 3162395)) (node (node (lf 119307817394325) (lf 81373255860236) (lf 119307817394325) (lf 119307817394325)) (lf 4228210715) (lf 53332690034775) (lf 3252619)) (node (node (lf 35736342732825) (lf 118757993938976) (lf 35736342732825) (lf 35736342732825)) (lf 56630687899719) (lf 1108016365720846534) (lf 131951865233436))) (node (node (node (lf 10268844169) (lf 125357211287616) (lf 10268844169) (lf 10268844169)) (node (lf 96768164659336) (lf 7674737355146901635140) (lf 96768164659336) (lf 96768164659336)) (lf 7449731147) (lf 16712130775)) (node (node (lf 10182728842672787832836) (lf 125358687682646) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16174686381) (lf 9076798002144061472918) (lf 3391789)) (node (node (lf 86871888846994) (lf 108861046964236) (lf 86871888846994) (lf 86871888846994)) (lf 106115691372719) (lf 6510288977) (lf 8043555118842196099096)) (node (node (lf 123705863938193) (lf 1359910) (lf 123705863938193) (lf 123705863938193)) (lf 1035945575462789314) (lf 1071986469458493610) (lf 105564659515436))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (node (lf 128654538793122) (lf 130855843250256) (lf 128654538793122) (lf 128654538793122)) (lf 12396716465226540187664) (lf 2105581)) (node (node (lf 10256777031044749778962) (lf 76974940848136) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12148170915) (lf 136903762043081) (lf 3440961)) (node (node (lf 103914654638235) (lf 90169885884436) (lf 103914654638235) (lf 103914654638235)) (lf 106115557105825) (lf 7181475939) (lf 109961363914776)) (node (node (lf 11476967587) (lf 107763548586026) (lf 11476967587) (lf 11476967587)) (lf 114912455614661) (lf 62129856929839) (lf 125355869110316)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 118760007204926) (lf 125905692565667) (lf 125905692565667)) (lf 15772278987) (lf 141303419363537)) (node (node (lf 14026940557) (lf 131955757547606) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 12470404365078690807826) (lf 3211529)) (node (node (lf 48929945346057) (lf 7305793433487435923464) (lf 48929945346057) (lf 48929945346057)) (lf 11437512780695877238806) (lf 122610245066907) (lf 3457383)) (node (node (lf 10805829787) (lf 107762474844186) (lf 10805829787) (lf 10805829787)) (lf 8338874188302428700867) (lf 129757741859012) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 1654858) (lf 12282290339) (lf 12282290339)) (lf 14027366541) (lf 1859795)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 119311441649815) (lf 3178785)) (node (node (lf 7969714099905612644488) (lf 87970325725196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953559221) (lf 123710025162959) (lf 3449251)) (node (node (lf 87046200935750735069642768) (lf 118757993938976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 113812943986883) (lf 1108016365720617126) (lf 8486466129995403804700))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 7969930296323065118788) (lf 1400875) (lf 1400875)) (lf 14966989007) (lf 16577650871)) (node (node (lf 86321931657349) (lf 125358956118106) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 66526963769431) (lf 3375413)) (node (node (lf 1286173) (lf 130851279847436) (lf 1286173) (lf 1286173)) (lf 105565935485086) (lf 141302345490649) (lf 7084360455804573614104)) (node (node (lf 123708011454617) (lf 118758396592166) (lf 123708011454617) (lf 123708011454617)) (lf 44535120453701) (lf 15906726117) (lf 109962706092076))) (node (node (node (lf 1695903) (lf 131954818023496) (lf 1695903) (lf 1695903)) (lf 24741897609229) (lf 123709085573321) (lf 17249018097)) (node (node (lf 100615985504407) (lf 84671522357256) (lf 100615985504407) (lf 100615985504407)) (lf 819754100241744018) (lf 123709622395033) (lf 3342661)) (node (node (lf 103914654638221) (lf 118757188632596) (lf 103914654638221) (lf 103914654638221)) (lf 1153027620231151776) (lf 15504023779) (lf 125354526933016)) (node (node (lf 12013854883) (lf 130853293113386) (lf 12013854883) (lf 12013854883)) (lf 114912455614601) (lf 132507192090799) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 7896071254737473241142) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 108864805060676) (lf 15369347237) (lf 15369347237)) (lf 120410416439491) (lf 1153054011731837104)) (node (node (lf 11879587985) (lf 125358956118106) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 14698569923) (lf 3195149)) (node (node (lf 48930482233353) (lf 7674737322161552801800) (lf 48930482233353) (lf 48930482233353)) (lf 135802505322663) (lf 122060489244826) (lf 3457387)) (node (node (lf 10671579287) (lf 8191210137324945391642) (lf 10671579287) (lf 10671579287)) (lf 13490495683) (lf 129757741613220) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 130855843250256) (lf 15503646887) (lf 15503646887)) (lf 114362766885004) (lf 2023543)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 11879702701) (lf 118211661586583) (lf 3309861)) (node (node (lf 972865490711117960) (lf 93467883945996) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685058205) (lf 1008928926708973774) (lf 3219847)) (node (node (lf 123705863954589) (lf 7969786163542802956324) (lf 123705863954589) (lf 123705863954589)) (lf 127007486189767) (lf 1630363545429098570) (lf 126454307012636))) (node (node (node (lf 10537279629) (lf 117660629778496) (lf 10537279629) (lf 10537279629)) (node (lf 96218878664867) (lf 111063962566726) (lf 96218878664867) (lf 96218878664867)) (lf 16040714443) (lf 25233924214)) (node (node (lf 702645114753925252) (lf 131956428636256) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855301943827497320592) (lf 66526426882073) (lf 3359031)) (node (node (lf 15944730714125) (lf 114358605185036) (lf 15944730714125) (lf 15944730714125)) (lf 175926223028272) (lf 123709622460577) (lf 100065759117336)) (node (node (lf 8265006124671624773784) (lf 96768432144426) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 44535120453641) (lf 1974509) (lf 125355869110316))) (node (node (node (lf 1140957193) (lf 117661166649416) (lf 1140957193) (lf 1140957193)) (lf 1351104630041640972) (lf 14027399313) (lf 17248952513)) (node (node (lf 118209782145171) (lf 93467615510536) (lf 118209782145171) (lf 118209782145171)) (lf 169328347856916) (lf 1008925627905540248) (lf 3244363)) (node (node (lf 846763051944411276) (lf 8191048005539336503318) (lf 846763051944411276) (lf 846763051944411276)) (lf 5033730115) (lf 15772475619) (lf 136349643374616)) (node (node (lf 8338730055520019054755) (lf 1441840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119311039013001) (lf 131407411994799) (lf 117659824472116))))) (node (node (node (node (node (lf 548869) (lf 128654940913716) (lf 548869) (lf 548869)) (node (lf 10773348927599370608674) (lf 114361021104176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 972891882211819656) (lf 1080995317645164718)) (node (node (lf 3288473609) (lf 128656283091016) (lf 3288473609) (lf 3288473609)) (lf 6936768500368374268044) (lf 123709085524113) (lf 3260675)) (node (node (lf 963870386419859607) (lf 108860778528776) (lf 963870386419859607) (lf 963870386419859607)) (lf 103366241173652) (lf 1794139) (lf 3178845)) (node (node (lf 6375612447) (lf 108861718052886) (lf 6375612447) (lf 6375612447)) (lf 14161584323) (lf 8634112179769926238370) (lf 125354526933016))) (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1605700) (lf 125905692565637) (lf 125905692565637)) (lf 14027415749) (lf 974947)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 52232641372183) (lf 3277077)) (node (node (lf 119307817394327) (lf 114358336749576) (lf 119307817394327) (lf 119307817394327)) (lf 1107986125593821334) (lf 745501) (lf 3539313)) (node (node (lf 14966841503) (lf 107762877497376) (lf 14966841503) (lf 14966841503)) (lf 125907571875973) (lf 13208400238163494748198) (lf 125354795368476))) (node (node (node (lf 1188989885655097348) (lf 117660629778496) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11879620745) (lf 1949806) (lf 11879620745) (lf 11879620745)) (lf 6376005711) (lf 7986798647)) (node (node (lf 29138736029715) (lf 136355548954736) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 8191327264458147414166) (lf 3244331)) (node (node (lf 120407194837147) (lf 7969786150348663422988) (lf 120407194837147) (lf 120407194837147)) (lf 4362592303) (lf 1843297) (lf 7084324427007554584600)) (node (node (lf 106113677893785) (lf 7969885242734605287460) (lf 106113677893785) (lf 106113677893785)) (lf 127008023109831) (lf 131407411765419) (lf 98967589650476))) (node (node (node (lf 11611119757) (lf 136352327729216) (lf 11611119757) (lf 11611119757)) (node (lf 1053937981860438178) (lf 114362765934666) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1712209) (lf 140754200477912)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 123709622509769) (lf 3473723)) (node (node (lf 1946329101) (lf 7010456383720266088468) (lf 1946329101) (lf 1946329101)) (lf 106115691323553) (lf 1153045214162190496) (lf 109961363914776)) (node (node (lf 2885984291) (lf 122057199960106) (lf 2885984291) (lf 2885984291)) (lf 48933703852041) (lf 1957999) (lf 1409068)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 108864402407486) (lf 12148056227) (lf 12148056227)) (lf 1486246157188972619) (lf 202317723713616)) (node (node (lf 9731940489) (lf 125358687682646) (lf 9731940489) (lf 9731940489)) (lf 8707709974640019669132) (lf 6107619411) (lf 3547567)) (node (node (lf 13745439023113) (lf 122054918258696) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 6107521051) (lf 3457381)) (node (node (lf 4228112407) (lf 8191210135125922136086) (lf 4228112407) (lf 4228112407)) (lf 15235342531) (lf 1603336999258325028) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (node (lf 1324087980348203042) (lf 1622086) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 13624713357) (lf 2023651)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 135804653084887) (lf 3195163)) (node (node (lf 119307280490633) (lf 7010429357724455305228) (lf 119307280490633) (lf 119307280490633)) (lf 172627486720042) (lf 123710025195735) (lf 3375481)) (node (node (lf 53328528777241) (lf 122056528871456) (lf 53328528777241) (lf 53328528777241)) (lf 12027664488512367419458) (lf 1108016365720846502) (lf 136349911810076))) (node (node (node (lf 13490069641) (lf 126456722931776) (lf 13490069641) (lf 13490069641)) (node (lf 11141415048) (lf 7969885260326791331908) (lf 11141415048) (lf 11141415048)) (lf 7449731143) (lf 16712130743)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 9076798001593970114710) (lf 3522861)) (node (node (lf 119857371906203) (lf 111060070252556) (lf 119857371906203) (lf 119857371906203)) (lf 106115691372703) (lf 6510288929) (lf 8264916047727113371672)) (node (node (lf 123708011454621) (lf 107763280150566) (lf 123708011454621) (lf 123708011454621)) (lf 1035945575865450695) (lf 1062978719843958954) (lf 7896071249239915102252))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 122060286967896) (lf 1417261) (lf 1417261)) (lf 14027448521) (lf 2105533)) (node (node (lf 87421443301523) (lf 7969624018563054534664) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 119311441666201) (lf 3522881)) (node (node (lf 86322065875085) (lf 93468420816916) (lf 86322065875085) (lf 86322065875085)) (lf 141300197630113) (lf 6778806339) (lf 117657945423896)) (node (node (lf 12013838499) (lf 108863060230186) (lf 12013838499) (lf 12013838499)) (lf 119310502125765) (lf 62129856897103) (lf 136350985551916)))) (node (node (node (node (lf 106663500726404) (lf 136351522422836) (lf 106663500726404) (lf 106663500726404)) (node (lf 125906229436579) (lf 122058542137406) (lf 125906229436579) (lf 125906229436579)) (lf 14698504387) (lf 141303419363505)) (node (node (lf 10805715081) (lf 136353804124246) (lf 10805715081) (lf 10805715081)) (lf 3154468903) (lf 14698602707) (lf 3227913)) (node (node (lf 18143619751945) (lf 7674728314962298044424) (lf 18143619751945) (lf 18143619751945)) (lf 105015642841255) (lf 122610245001371) (lf 3359083)) (node (node (lf 10805829783) (lf 118757591285786) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 129757741858980) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 119858981978166) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 130855440597066) (lf 15503515811) (lf 15503515811)) (lf 15906513037) (lf 1859763)) (node (node (lf 14161191059) (lf 1867876) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 135804250415255) (lf 3244321)) (node (node (lf 972865490711134356) (lf 7010483400919983849484) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953559213) (lf 123710025162911) (lf 3473785)) (node (node (lf 87046201075363972919787536) (lf 130852622024736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 118210990497987) (lf 9076870067985174806694) (lf 8634040082585348653084))) (node (node (node (lf 1206980094371930116) (lf 1572928) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7181017131) (lf 114362363281476) (lf 7181017131) (lf 7181017131)) (lf 16040730831) (lf 1117028512710705334)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (lf 16174817457) (lf 53332287348761) (lf 3391797)) (node (node (lf 18143888236565) (lf 7969885229540465754124) (lf 18143888236565) (lf 18143888236565)) (lf 864796144030826654) (lf 123710025179297) (lf 98966247473176)) (node (node (lf 123708011454609) (lf 130853024677926) (lf 123708011454609) (lf 123708011454609)) (lf 48933166964805) (lf 1941739) (lf 117659287601196))) (node (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (lf 26941055082509) (lf 132506252353743) (lf 17249018081)) (node (node (lf 118208171548823) (lf 87970057289736) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 136904298930329) (lf 3162439)) (node (node (lf 720662262378037388) (lf 1212436) (lf 720662262378037388) (lf 720662262378037388)) (lf 1153027620231053472) (lf 15772459235) (lf 126454038577176)) (node (node (lf 15235080355) (lf 104465416306736) (lf 15235080355) (lf 15235080355)) (lf 119310502125705) (lf 132507192058063) (lf 7896071253637961613364)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 111063828348996) (lf 12148056197) (lf 12148056197)) (lf 129206509461699) (lf 1085498367919390896)) (node (node (lf 14027071633) (lf 128657491050586) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 14698569875) (lf 3244301)) (node (node (lf 88520954929301) (lf 7969885227341442498568) (lf 88520954929301) (lf 88520954929301)) (lf 135802505322647) (lf 122060489179290) (lf 3285391)) (node (node (lf 12819095707) (lf 90170691190816) (lf 12819095707) (lf 12819095707)) (lf 125907571876035) (lf 1892455) (lf 109961632350236))) (node (node (node (lf 7231862348606289805445) (lf 128655075131446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 122060286967896) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 129756332376204) (lf 8121147495)) (node (node (lf 12013756563) (lf 1884262) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 135804653068487) (lf 3162407)) (node (node (lf 1269787) (lf 7010528436916257636364) (lf 1269787) (lf 1269787)) (lf 12684992669) (lf 1008928926708973726) (lf 3416479)) (node (node (lf 106113677910169) (lf 96768029491236) (lf 106113677910169) (lf 106113677910169)) (lf 127008023060679) (lf 1630363545429098538) (lf 128653330300956))) (node (node (node (lf 11611021453) (lf 123158187999296) (lf 11611021453) (lf 11611021453)) (node (lf 129204361732267) (lf 7969930297422576746566) (lf 129204361732267) (lf 129204361732267)) (lf 14966972615) (lf 206716307161176)) (node (node (lf 810733705035423890) (lf 136354475212896) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466419) (lf 66526963769417) (lf 3522871)) (node (node (lf 1946378261) (lf 118756651761676) (lf 1946378261) (lf 1946378261)) (lf 175926223028256) (lf 1153045214564909264) (lf 105563317338136)) (node (node (lf 8265006124671624773776) (lf 104465013653546) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 48933166964745) (lf 16175177901) (lf 126455380754476))) (node (node (node (lf 2214731789) (lf 119860189937736) (lf 2214731789) (lf 2214731789)) (lf 97318390292645) (lf 16175079633) (lf 17248821441)) (node (node (lf 118209782210711) (lf 93467615510536) (lf 118209782210711) (lf 118209782210711)) (lf 169328347742228) (lf 1117015867454570648) (lf 3342667)) (node (node (lf 846764701413179532) (lf 87970996813846) (lf 846764701413179532) (lf 846764701413179532)) (lf 5570601027) (lf 15504007363) (lf 1245208)) (node (node (lf 1351717) (lf 130853695766576) (lf 1351717) (lf 1351717)) (lf 972891882211819716) (lf 1080995317913796814) (lf 119858847760436))))) (node (node (node (node (node (lf 1161964990027153412) (lf 131953475846196) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10773348923200854310916) (lf 118759067680816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 972891882211803272) (lf 1076488969238724782)) (node (node (lf 5435957257) (lf 131954818023496) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486564) (lf 132505178546321) (lf 3326211)) (node (node (lf 963870386419851410) (lf 111059801817096) (lf 963870386419851410) (lf 963870386419851410)) (lf 99517749035156) (lf 6376087579) (lf 3318163)) (node (node (lf 2080595991) (lf 118757322850326) (lf 2080595991) (lf 2080595991)) (lf 15235326147) (lf 1876069) (lf 8634112137980363456536))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 130855037943876) (lf 125906229436549) (lf 125906229436549)) (lf 15906513099) (lf 974899)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 119311441748167) (lf 3162391)) (node (node (lf 119307280507017) (lf 118756383326216) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220062870) (lf 794653) (lf 3359091)) (node (node (lf 8191210140627843104918) (lf 108862389141536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15369543813) (lf 127008828350631) (lf 126454307012636))) (node (node (node (lf 10268778629) (lf 119859653066816) (lf 10268778629) (lf 10268778629)) (node (lf 96768164659336) (lf 108864402407486) (lf 96768164659336) (lf 96768164659336)) (lf 5302214727) (lf 7986667575)) (node (node (lf 29139004465171) (lf 1966192) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 9076798002144061571222) (lf 3260715)) (node (node (lf 120407060603027) (lf 96766418878476) (lf 120407060603027) (lf 120407060603027)) (lf 4362592287) (lf 53332690018385) (lf 94568200896536)) (node (node (lf 123705863938201) (lf 7969930278730879074340) (lf 123705863938201) (lf 123705863938201)) (lf 963883583378350274) (lf 1071986469458690250) (lf 8633895976193365557292))) (node (node (node (lf 774704907479523460) (lf 117661166649416) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128654538801323) (lf 130855440597066) (lf 128654538801323) (lf 128654538801323)) (lf 62128917192777) (lf 16712122584)) (node (node (lf 47832447049751) (lf 136355146301546) (lf 47832447049751) (lf 47832447049751)) (lf 450611) (lf 136904298930391) (lf 3350935)) (node (node (lf 88521223397525) (lf 87970862596116) (lf 88521223397525) (lf 88521223397525)) (lf 141300197744817) (lf 1859683) (lf 7896107267041817853976)) (node (node (lf 2886000675) (lf 1392682) (lf 2886000675) (lf 2886000675)) (lf 12101460473106039095364) (lf 62129856929895) (lf 8634040091381441675308)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 111063425695806) (lf 15369281699) (lf 15369281699)) (lf 13893198019) (lf 202317723713584)) (node (node (lf 10805715085) (lf 126458199326806) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 5839151171) (lf 3383707)) (node (node (lf 18143619768329) (lf 1114120) (lf 18143619768329) (lf 18143619768329)) (lf 11437512784544503578662) (lf 52232909840411) (lf 3539301)) (node (node (lf 6375596055) (lf 7010483408616565243930) (lf 6375596055) (lf 6375596055)) (lf 14161633475) (lf 195719848296484) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 1490998) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368627269666) (lf 130855172161606) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 15906463885) (lf 2023635)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 122610110881943) (lf 3277083)) (node (node (lf 119307817394313) (lf 82472767504396) (lf 119307817394313) (lf 119307817394313)) (lf 172627486720026) (lf 123710025195727) (lf 3408249)) (node (node (lf 53330676293661) (lf 1310752) (lf 53330676293661) (lf 53330676293661)) (lf 12027736546106405347394) (lf 1071983720075411622) (lf 1277980))) (node (node (node (lf 13490135177) (lf 128655746220096) (lf 13490135177) (lf 13490135177)) (node (lf 11812520072) (lf 108864805060676) (lf 11812520072) (lf 11812520072)) (lf 14027448523) (lf 16577781975)) (node (node (lf 99516071190675) (lf 136353804124246) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607917) (lf 1777753) (lf 3178801)) (node (node (lf 119857237680274) (lf 118756651761676) (lf 119857237680274) (lf 119857237680274)) (lf 105565935550638) (lf 6510223393) (lf 8486276976612030644248)) (node (node (lf 106113677861009) (lf 108862791794726) (lf 106113677861009) (lf 106113677861009)) (lf 1035945575865442498) (lf 1071985919098699946) (lf 8633941012189639344172))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 130856380121176) (lf 26941055131685) (lf 26941055131685)) (lf 15101206735) (lf 1941693)) (node (node (lf 100615582834835) (lf 81372987424776) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 136903762043033) (lf 3547567)) (node (node (lf 88521223348365) (lf 104463537258516) (lf 88521223348365) (lf 88521223348365)) (lf 869299194305052832) (lf 7181492323) (lf 119856968712216)) (node (node (lf 15235063971) (lf 114360618450986) (lf 15235063971) (lf 15235063971)) (lf 110514274869385) (lf 132507192090855) (lf 100067638165556)))) (node (node (node (node (lf 872488965) (lf 7379562420672666271798) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 1556542) (lf 12148121765) (lf 12148121765)) (lf 15772246211) (lf 132507191877809)) (node (node (lf 11879456905) (lf 1753174) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 14430134467) (lf 3326217)) (node (node (lf 48930482233365) (lf 7969876220142187741192) (lf 48930482233365) (lf 48930482233365)) (lf 105015642841239) (lf 120410684874907) (lf 3391851)) (node (node (lf 12819112095) (lf 1261594) (lf 12819112095) (lf 12819112095)) (lf 55530236715075) (lf 125909249589412) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 118761215164496) (lf 12282355879) (lf 12282355879)) (lf 15906414733) (lf 1728691)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 122609976631495) (lf 3227941)) (node (node (lf 972861642219094152) (lf 7969732107153134878732) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953559197) (lf 122610245099727) (lf 3539321)) (node (node (lf 88521357631641) (lf 7969759141945038684196) (lf 88521357631641) (lf 88521357631641)) (lf 127007083520195) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 1206988890464952324) (lf 8412679173491640680512) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7181033515) (lf 118760409858116) (lf 7181033515) (lf 7181033515)) (lf 13893198023) (lf 2039929)) (node (node (lf 99516071190661) (lf 9150612004428334268512) (lf 99516071190661) (lf 99516071190661)) (lf 16174686353) (lf 66526426882121) (lf 3424565)) (node (node (lf 18143888236557) (lf 108861046964236) (lf 18143888236557) (lf 18143888236557)) (lf 105015575691422) (lf 123710025113761) (lf 98966247473176)) (node (node (lf 7084274890716363292816) (lf 96768432144426) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 40136939708425) (lf 15906726061) (lf 119858310889516))) (node (node (node (lf 113261375897744) (lf 1638472) (lf 113261375897744) (lf 113261375897744)) (lf 1351106279510458404) (lf 15101206729) (lf 17249018049)) (node (node (lf 118209782161559) (lf 90169080578056) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 136903761928345) (lf 3293511)) (node (node (lf 846764701413228692) (lf 130851816718356) (lf 846764701413228692) (lf 846764701413228692)) (lf 1153027620096835744) (lf 15369789635) (lf 128653061865496)) (node (node (lf 12013887651) (lf 108863462883376) (lf 12013887651) (lf 12013887651)) (lf 114912455598217) (lf 132507192058031) (lf 105565196386356)))) (node (node (node (node (lf 1409392645) (lf 117659958689846) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 114362363281476) (lf 15369412773) (lf 15369412773)) (lf 129207314800843) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 131956025983066) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 981902380672499858) (lf 3260685)) (node (node (lf 84122774184073) (lf 108860778528776) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 120410617757850) (lf 3408241)) (node (node (lf 14966579355) (lf 93469226123296) (lf 14966579355) (lf 14966579355)) (lf 15369543875) (lf 61029808136231) (lf 117658213859356))) (node (node (node (lf 1188963496839159812) (lf 136351656640566) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11879637157) (lf 1769560) (lf 11879637157) (lf 11879637157)) (lf 129755929673868) (lf 8121147479)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 122609976533143) (lf 3211559)) (node (node (lf 6107144219) (lf 7969759128750899150860) (lf 6107144219) (lf 6107144219)) (lf 864795044384964764) (lf 1008928926708908190) (lf 3383707)) (node (node (lf 123705863954585) (lf 104464611000356) (lf 123705863954585) (lf 123705863954585)) (lf 118211393151171) (lf 1630361895557480490) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 114362497499206) (lf 129204227498147) (lf 129204227498147)) (lf 16040714439) (lf 25233924184)) (node (node (lf 810731505810817156) (lf 128658162139236) (lf 810731505810817156) (lf 810731505810817156)) (lf 3691421747) (lf 53332287234073) (lf 3359035)) (node (node (lf 1946378253) (lf 82473304375316) (lf 1946378253) (lf 1946378253)) (lf 175926222913568) (lf 1013431976446263456) (lf 8412580072309605793816)) (node (node (lf 8265006124671624741008) (lf 108863060230186) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 48933703852101) (lf 1941733) (lf 128654404042796))) (node (node (node (lf 3288473613) (lf 123158724870216) (lf 3288473613) (lf 3288473613)) (lf 103915728511141) (lf 15101206673) (lf 1157561459784024256)) (node (node (lf 819742003801809042) (lf 7969786148149640167432) (lf 819742003801809042) (lf 819742003801809042)) (lf 99517816152213) (lf 1117012018962432152) (lf 3244369)) (node (node (lf 1302559) (lf 90170020102166) (lf 1302559) (lf 1302559)) (lf 5033746499) (lf 15504007331) (lf 8265105198911463276568)) (node (node (lf 55528894275619) (lf 7969885249331675054128) (lf 55528894275619) (lf 55528894275619)) (lf 7969930299079227113608) (lf 1080995317913796782) (lf 123157382692916))))) (node (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608644) (lf 130853695766576) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1663051) (lf 1974385)) (node (node (lf 5436088337) (lf 119861129461846) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 132506252353681) (lf 3449251)) (node (node (lf 1253401) (lf 114358336749576) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 6107586635) (lf 3375461)) (node (node (lf 4228112411) (lf 1228822) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 195719848542276) (lf 126454038577176))) (node (node (node (lf 9463472261) (lf 128655075131446) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 114362497499206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027415693) (lf 811059)) (node (node (lf 5570207763) (lf 128657893703776) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 119311441748119) (lf 3227927)) (node (node (lf 88520954912905) (lf 130851011411976) (lf 88520954912905) (lf 88520954912905)) (lf 9076653868811560468630) (lf 191321466421276) (lf 3391859)) (node (node (lf 1318945) (lf 114359947362336) (lf 1318945) (lf 1318945)) (lf 1026930679425286276) (lf 131407143297191) (lf 128653330300956))) (node (node (node (lf 13490004101) (lf 123158187999296) (lf 13490004101) (lf 13490004101)) (node (lf 11812520100) (lf 118760007204926) (lf 11812520100) (lf 11812520100)) (lf 6375989323) (lf 16712130791)) (node (node (lf 29139004497941) (lf 2031736) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 9076770979996205891734) (lf 3375405)) (node (node (lf 120407194820755) (lf 104463000387596) (lf 120407194820755) (lf 120407194820755)) (lf 35738356211743) (lf 53332689952801) (lf 7895981166252251250712)) (node (node (lf 106113677893777) (lf 8191327236412815376420) (lf 106113677893777) (lf 106113677893777)) (lf 1035941177416278210) (lf 1071986469458690218) (lf 100067101294636))) (node (node (node (lf 1216014783430770704) (lf 119860189937736) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 128654404575394) (lf 118761215164496) (lf 128654404575394) (lf 128654404575394)) (lf 12396644407632502259728) (lf 17181909208)) (node (node (lf 10256632915856673923090) (lf 136355548954736) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12282405043) (lf 123709622509721) (lf 3375425)) (node (node (lf 88521223397517) (lf 7010483405318030360596) (lf 88521223397517) (lf 88521223397517)) (lf 141300197744801) (lf 6913040483) (lf 8265042148516679974936)) (node (node (lf 11208532131) (lf 130853293113386) (lf 11208532131) (lf 11208532131)) (lf 12101460473106039078920) (lf 62129856929871) (lf 8634103141776224976940)))) (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 114361960628286) (lf 99517413499043) (lf 99517413499043)) (lf 14698537163) (lf 202317723467824)) (node (node (lf 11879456909) (lf 128657222615126) (lf 11879456909) (lf 11879456909)) (lf 3288719403) (lf 5839151123) (lf 3178761)) (node (node (lf 48930482233367) (lf 130851011411976) (lf 48930482233367) (lf 48930482233367)) (lf 11437512784544503578646) (lf 122610245066955) (lf 3359079)) (node (node (lf 6375858207) (lf 104463939911706) (lf 6375858207) (lf 6375858207)) (lf 15235375299) (lf 125909316706469) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 8486466144289054965814) (lf 10000375941) (lf 10000375941)) (node (lf 1324114369164197927) (lf 118760812511306) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 15906513093) (lf 2023603)) (node (node (lf 10403094675) (lf 128658162139236) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 135804250415303) (lf 3326235)) (node (node (lf 720660063086346376) (lf 7010456379322219577356) (lf 720660063086346376) (lf 720660063086346376)) (lf 172626681348122) (lf 123710025195679) (lf 3424633)) (node (node (lf 53330676293657) (lf 130852622024736) (lf 53330676293657) (lf 53330676293657)) (lf 12027736550504854511682) (lf 1108012517094375590) (lf 8043744272225569259548))) (node (node (node (lf 900803498022609028) (lf 131954281152576) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11812503688) (lf 111063828348996) (lf 11812503688) (lf 11812503688)) (lf 14027448519) (lf 16577781943)) (node (node (lf 99516339626131) (lf 9150612001129799385178) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 53332287348809) (lf 3211569)) (node (node (lf 119857371898002) (lf 1146892) (lf 119857371898002) (lf 119857371898002)) (lf 105565935550622) (lf 123710025179345) (lf 8633850929201975492632)) (node (node (lf 123705863905425) (lf 114360350015526) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 16175177963) (lf 105564659515436))) (node (node (node (lf 1433759) (lf 128656283091016) (lf 1433759) (lf 1433759)) (lf 26941055131661) (lf 16174948559) (lf 17181802684)) (node (node (lf 118207768879251) (lf 82472499068936) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 136904298930377) (lf 3227973)) (node (node (lf 103914654638229) (lf 114359142055956) (lf 103914654638229) (lf 103914654638229)) (lf 1153027620231151792) (lf 7181459523) (lf 123155503644696)) (node (node (lf 11476983971) (lf 118758665027626) (lf 11476983971) (lf 11476983971)) (lf 119311039013063) (lf 132507192090831) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 130854635290686) (lf 11611185285) (lf 11611185285)) (lf 15772377291) (lf 1153054011731837136)) (node (node (lf 14026940553) (lf 123159932829786) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 14430134419) (lf 3178765)) (node (node (lf 48929945329673) (lf 107761266884616) (lf 48929945329673) (lf 48929945329673)) (lf 105015642742935) (lf 122060489244874) (lf 3441003)) (node (node (lf 14966595743) (lf 130852219371546) (lf 14966595743) (lf 14966595743)) (lf 1459205866317692932) (lf 1062975421309026468) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 1704016) (lf 15503581351) (lf 15503581351)) (lf 129756332376260) (lf 135255098540210)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 11216124826914795126800) (lf 122609976631447) (lf 3260709)) (node (node (lf 972865490711134344) (lf 90169349013516) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685058221) (lf 122610245099679) (lf 3187075)) (node (node (lf 106113677910173) (lf 93469494558756) (lf 106113677910173) (lf 106113677910173)) (lf 118211393167559) (lf 61030076604459) (lf 125354795368476))) (node (node (node (lf 95118293082253) (lf 8486466149786613104704) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736874783114616866) (lf 130855037943876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14966972619) (lf 206716307161176)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607889) (lf 48934106505241) (lf 3522869)) (node (node (lf 2214830107) (lf 7969930265536739541004) (lf 2214830107) (lf 2214830107)) (lf 1581121) (lf 141302345441489) (lf 100065759117336)) (node (node (lf 8264866511433774596240) (lf 7969786166841337839658) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 48933703852103) (lf 16175177957) (lf 123156845821996))) (node (node (node (lf 1187857) (lf 8265105225299742343240) (lf 1187857) (lf 1187857)) (lf 1351106279510458380) (lf 16174948553) (lf 17248952545)) (node (node (lf 100615985488019) (lf 7969732104954111623176) (lf 100615985488019) (lf 100615985488019)) (lf 169328347856932) (lf 1117015867454570696) (lf 3457353)) (node (node (lf 846764701413228684) (lf 7010456384819777716246) (lf 846764701413228684) (lf 846764701413228684)) (lf 4765294659) (lf 15369789603) (lf 131951596797976)) (node (node (lf 15235113123) (lf 118759067680816) (lf 15235113123) (lf 15235113123)) (lf 119310502109321) (lf 131407411994831) (lf 109963242962996)))) (node (node (node (node (lf 2483134469) (lf 119858981978166) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 118760409858116) (lf 15369281669) (lf 15369281669)) (lf 129207314768067) (lf 1153054011731607728)) (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 1761367) (lf 3293453)) (node (node (lf 119307280507029) (lf 111059801817096) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974220161190) (lf 999919527894007962) (lf 3457393)) (node (node (lf 12819095703) (lf 96767761055776) (lf 12819095703) (lf 12819095703)) (lf 15369576645) (lf 13208400242012121219142) (lf 119857237147676))) (node (node (node (lf 9740205143287027277828) (lf 109964048269376) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11208532105) (lf 130856380121176) (lf 11208532105) (lf 11208532105)) (lf 129756332327052) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460911) (lf 135804116066455) (lf 3309863)) (node (node (lf 10404368998033204142098) (lf 93467883945996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 1008928926440472734) (lf 85772107743256)) (node (node (lf 123708011454623) (lf 118758262374436) (lf 123708011454623) (lf 123708011454623)) (lf 127007486173379) (lf 131407411962059) (lf 136349911810076))) (node (node (node (lf 10537246853) (lf 126456722931776) (lf 10537246853) (lf 10537246853)) (node (lf 129204361715875) (lf 118760544075846) (lf 129204361715875) (lf 129204361715875)) (lf 16040845519) (lf 140754200477912)) (node (node (lf 810733704834072708) (lf 131956697071716) (lf 810733704834072708) (lf 810733704834072708)) (lf 434227) (lf 66526963769369) (lf 3391803)) (node (node (lf 18143888187405) (lf 82473304375316) (lf 18143888187405) (lf 18143888187405)) (lf 106115691421873) (lf 1153045214564909216) (lf 8486367048604578218008)) (node (node (lf 8265006124671490523280) (lf 114360618450986) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 44535120437257) (lf 15906676909) (lf 131952938975276))) (node (node (node (lf 5435957261) (lf 125357748158536) (lf 5435957261) (lf 5435957261)) (lf 97318390243469) (lf 16174948497) (lf 3195139)) (node (node (lf 963857191877664914) (lf 104462731952136) (lf 963857191877664914) (lf 963857191877664914)) (lf 103915996881045) (lf 9150593986187843141784) (lf 3342673)) (node (node (lf 2214846491) (lf 104463671476246) (lf 2214846491) (lf 2214846491)) (lf 13356277955) (lf 15772442819) (lf 117657945423896)) (node (node (lf 55528894341157) (lf 108863462883376) (lf 55528894341157) (lf 55528894341157)) (lf 936859236700815496) (lf 8855513644349823500462) (lf 125356405981236))))))
set_option maxRecDepth 524288 in
private def p21483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8430a84530bfd2e7629a8b9b8926145a5ccc199016a05225cbc5e108792e56278855c972702ec0a44b91953e2ac40ed4b8f892614ac28b4165815e06440b2814896bb17445ae4b8d8292052c05e8516971709b40f182b69713068c29f4b8780c605da5adc60316b618025c2c58116a12e0e14f82d897030e2c1c4863696ff0ce41804b7d86d60da43374b7b889e0f1a5bcc3ef07952dde056811d01b12dd6315866096e70b9c1804b71834203f25b7c5d30b952db62b9859096d701e400a803c96770a7c0d18b3a96d317643374aa183462a8235ac1e304ae1ad41024b6781b20384058830096cb180c30085790b9517be2f7807496c702b40824b6187060e9a5afc45f0e712a861568aa096bb15cc2e54b5b8af216ba586c5cf0b9506c658681b096b3113c1e24b5780d601a41a846b18dda1ac25a7c0cf0416004a595c0c916031a8c341473d86fe0f3239dc19506a11a4e34980408e730ab4301473788ea2d3a394c5d505090a1e0cf8aee85070a1c33682828e4b11dc31042b7851e0adc12b4721855a0d42140c031011a0a040b880648e37174c3374719801a02dc18182268e27177454047118d2600f21c1c385070618da35ac6b50d850c9619280fe8e1f00d406e43258ca20c7a18ec31d0c5e0c921d6c6bf0759130e26184c48e170a4c58046c98e761b22340c7290d011ad639486b48ddb1cdc59546eb8dda1baa36bc6ed0dad1b2e37686ca8e0b1c8438c47038e421c4237bc7210ded1c06390870a8c531cf431446ff8e7a1c4a378c73d0e1d1b9637286fe8d731b9437846858e0a1ae2248c71b092119fe39c867e8c531c9431445278e06149a248c7010921001634280048d071a0c00246818d02001233fc67f00092a2604b8a889527026c5494aa9870e2aa254cc02d15312d562ee866e96a7064c08d8aee96a315fc0094b4f8cee18825a6c3370bc20a12574c5e1086d1b160cb855303ad1ab6249851c86e71b14356436d86e619ac1b646fb8dca1bea354c7370d510ad6574825305692d2e0ce8b3a9693064c03a4b4781da02fa5a2c37f074d2d0e1dd84c687eb00b41fa4b4188b616ca59fc4f10ac52cf604e844f00e92cee04e845100e92bf657e805496730afc03a4b37858201d2351c71b0d452cd62a984c68de71bcc34747238e461bb4375835c96072c0c0d94b3385262ba2598c29b00e90b3e1678074965f0c5c1aa4b2d88f618823dcc01500a91a862f287b880cf019c35087370d1e0102595c6a100cd1c9e39d87270c512bc60338af103652ca60cf831e964f0a8430246ef8e521bba57ecafd00cd2c9615086168d371a4c34d4b2383362c8614f83508dbf1cec36f4b038d4e1aca362c71b0d8909fe047827f16051ba639786e89007200c398c775018e1e9a397c7310e5d1b7616f82f88d1b0d6434686dc963f08f418f4ad195a20bda58ec47b0c392c6e16f82f69633066c1aa4b178ace29f258ac37515c702345714b1386aa06541ba4b1188a601d2587c45f0a792bee0458afa96170b7c5854b0d8d661a4e394869296170bdc368832c96131cf436e4b07870210fa582c27300a91b3e03883548d832b4432c42b78d821b3c15b4aab80522aaa569cad30cb11a6639c8698960700c40324b0183ca2be412b86bd0e721b0257fc1cb06e92bf635087370d2d2bee01380648deb009c01481788d7f1afc38286f495f3079411646cf8e721b3a57bc44d00e91a9e39486a695c705b457146a58e6e1a92572c03d00ce2b9434746cd8e361ab215ac6cd05692bd615483228d771cdc35d46ab8e721aaa579c289051a0a940f482688de71cdc37946b18d6206c2578cae50d612bbe05680fc95db072c2b047158e761c52575c2a504c92ba60f2822a95cf02d40a74ae58e6e1a82571c02f00c92b86034871f80d60d52344c6890e3d2b7e231843695bb087455946db88b615021a7c45b0ab50d361a7806f06991a2e34586da8da31b4436e4adb83e207cc31b4abf866a2afa56cc0f506452b5e31d86568dab1b5436e4ad585be196c569c2f915a31cb4369c73b0da51a1e39786870dd20d62567c3390cdd2b361738302959719c433046e78ce2197a346c68d0dcd2b261ad830f0dce1b6639e86d88da31cf43684ac785ba0be2562c04d08052b0e071830e8dab1cf439542d78e621b52161c2d7058601d2560c00d001e160a55fc1c700b205da55ec2a504c12aee2e98ab9882e10da55bc1e9054a098a55ac455070e1082559c33106012ac633986668d9b1aec39b86cc955f0ccc3374aad80da01c40eb4aab8126049c02741ed832e14f20f5c1eb03da18da261c64d098611541e34aa988aa0f12553c45708412a9632485389547185c31082a11543117c03a449d8166127254fc6750ccd2a7632386649537024c0c9812103ad2a66049812d07ee013a54bc1290a01077e05680d883b3077c03481d8952b13bc3334a938aaa2a462288488951f01bc0ed4a8d8542180a264c4c90c5a130a545c21d0b3114ee22783e906fe0f1a29cc53b00e214e2544c44f15110fd604b83f5009d2a261f88488950f125424b863506022a16112821300252a0e19d866e95030cd43374a7f83de098253ec6590b1229ee39687098e761c2253cc6350c5a08e4191447188e2120c03a4a77915213444484a758c7e196a539c2b30c1d29c61728341065529be0f782a30475) (q (ReplayFast.packedGroup 6 0x33ae22c860099d311d42b04ce783760dc2672c4d109b62192374c6e906b9338e24e863699c3125c31b4cdf892e03e45e84a1f943e242266ec6770ac12d8e5b1813699b70b2c14646d18e5e1b4458d4cd98bca22ea66bc3a90b3d3356162828c99a70e7c2cb4cd1874210fa667c3a50446165a666c2190b310a8e10c85928263013409841ef83de0a8c1344ccb89a21daa664c19103b5326e163828c969f0a9c3004b058c7e1fba045c08501151c6610d8b4e888302b438c437986f2110200fc01f1609293664d8a4c8e4b17643924beb86722faa0afc01d02bd31fe33c8c7e8237064c08d4b2f833e2cba607c2ab181d1ee603c87b8952b19cc54a4bb78ba22eda05ec19d0179331e0698bf694ff0a8c53f4cc58062089a661c45f054e01d20c7c45b0952063a660c007001e0e9a32dc7170cb532fe31985ae997b15cc2e885929977183c60a865c997318d41914b6382062d8c09c4cb7834614f2518ca31148616dc4f24cb58c8218f44714cb38eda148c39f4c918ca2193c1e449039102179444146db9922240a288c4b50db502f605e851096ef00a45bb4cb1833a0382657c57d002532b61bf8b589957174c2bf84150b8917f60f3823a8bf717ec03985fc995300cc03244d389a613644554c678c76159c6338658944f289c32c44678b3a119a653c519084108ae35e822a8aaf155c337403d8302020400b803c8dd31ba432e4ca585660d72388c181010200f2359c7110d65057e0af807b00a5328e2ec8592994319a421f41b187a2245a01ec10d036200f264fc5d718b13276399865c9933094c5384c9199323242526ca4d07c2297a64dc3d507b6295264cc3db07b2299a57cc29315f1240e481890907ae241a64bc91d07a6245a64ac63f19271b045634c9194ba0f8c52f4c8f8cae289e314872a934715c42c945b18c6218ac26342fb8da60bea2d6c5b10c5616b24c0c981021a268a50ec3d5145527d651383d5143927764ee826f13e9323620b85c499171784031843e99130df42044c8786860caa642c6d305ed320e2b3858695872b0c32e4c818bae164263fc333059a0dd263ec3d907be28625fac64b187d2f562ef866e95932f5c5f648ef9212043c47746fd821223ba085c6fd12ca042c4bd495f86762fd237ec10d0226257a37ccbd506011bbe2b885ae830f06140c38ac88d2702ec058817488cf0a64116408b88ce1a4c37e4027804e022c0274441888210241cb86ef0df131ee22e83c698f317dc2bc85a8965f0aa45974c7780da01ac30245118a22053a63ac4950c3f0e3c31b411b823603fa30dc61b0cd2187a639c40f173931c65d1865c98df11c42ad4c6d880e16e2635c7ff0f46031c3b84c698cee11ec2b14c678e5a1c242c34c658ca218da631c67b155d3186325866298bf15a42c34c5d8926145c5f084ca98b7105c21e4c598ae2164262bc6510981315633484110875314e2f28c518ada16e2627c33b0bc2018c1444c4d87360e8c0094c4b809a04d2624ca25121e0f545164c478c8e30fa622c5690b122f5e5eb870c988708541844c418c8e198261fc6750cc130f60e88132987707441ba4c398bae19ba61bc2d30c4130d610e8592980f13ac2624ac38e5a263636986dc92cf0b7406382f8926719345a1492b8ad21622345c2530b7519163228ac282ab055449541598c7e1a2a0aac15512ce0564499492b92562632345c30f0cb61a2c39a4a1184860dd201fc015180e00fa4b1c4750ac524be4c989e106522842495c96302be24ba0aac15302aa24aa224c1f503ee18da1d7c44906fa16741d74c3397ca1082618c0d5061130be25c8389079930b60cd81489857065403a4429885219ba614c099032e01d250fca1f07be28d2613c45d0795309614d827b184707a41304c218056013a60fca7b0cb1307624a84bb071618da60dc3b30025162e2b4858a983300e45b04c178e2e16ea60ac6890e65304e5d18a74980719246014c118df60012607c5a70475300e2728c02981b17742c8402380460322605c2a500e930262e985c6980f1a4434c87b8980b00e40094c038ce6197a096c093025a013a600c57b0c9e18da5ffc06d00d618025fec199016a04125fdc4a917f3116c1e54be188aa2f825fbc2e706720c0a5fac06302f52fce14f835497e32cec1ba4bef88be2a3259dcb3b0ac52fb62b3858897d7034c1814be9842a0c025f3c6750cdd2f96249851881c302bc0a440db81c2001c06d4be38b9e19ba5f0c387078d2f7e338866e97bb189c2c54bdb8bae18825ecc65f0c56164a5ebc6d705ed2f56319859697a703d45e8c65109952f3e3288320979b19e4169861897970cc410e8308979319ec2ad4bc78cee19ba5e2c3310cdd2f0e173830497830cc41814bbf882e14725dec1c50ab92eee37082d70db92ee632880f506412ede2b985c4976b072c1b84bb3882e145a5d8c57700252ebe336866b0c2d2eb60268404975719e4169837497530a941a84ba78cf219ba167c5770aea004a15ec2bd059d2e9658c856097471ba41ad4b19839206e403a4b07856609da397c2df065d1c5e397871693330b141b7498b8ad216f24bcc2a5163125de0468074831f0dfc1f583c4831b2c1c210418b831606144c5418b831625dc0c689988317062c0c3818f12f1262e0c4818713152506042807901062502379c6f300812e862bc85c4973f) (ReplayFast.packedGroup 6 0x4a72bc07304c103a605180e89cab0a941344e5386460c7c0cf80fe967f01a459f46ff86721bfa728c3390c6618ac2d88beb060613040d080cf01f935f66be851c9c9f0ab43024e4d88b60f1a71dce3b0fd520f61a0883c9c97053c0ba4e498ae6175c5db85cb03d238ca723c2e718c939162098436864b0c9418e4a858286146237fca851c5e1bfa721c64f1c4a18da37fc0cf060516ee37f85ba9c830dfc717486184a621823b3c9db137a09b44f947658eca1d9a6d4cda9115938fe1918e3d817218da71dc25311c938e63288ce09c6f164c31983009c6b175c2b985cb19ee38ce2e585f104c138c606780129c5f0ba417580129c4b0bb47124e2d9c5204bc079814e9c5712cc25386369c5303bc0974e278a663372712c2ef002538863b184df10d1265e4cb89e70652285a703ce07011922ae1918e21063d13763bc84dd1155388e0a2851c9c430a940cf83509c3f050406581b502e53876328849705de18da70dc17b02f206d40a74e199b1e231a70bc65115b1385658d88088da31b444094e1380c610ea708c0f50639383e06983089b0f18d418f4bd38a022f4c27b48519b0e2142706c1430a392f4607d8bd09c17192c70540b1816202cc31b4e0b85de0c7a704c1970a7d33ee0e08cfa9c0f065c0ba42a38ae617541514e0589361462701c63b1195380622d8402831b063421d476b89c21daa6ffc88f09b21dd26fec7d309aa1f426fdc86f09aa223a26bc8930ef2135c4394b71898e2dc42604df997fa05d22dec251080e16f26fbc231064537d61bf83c89be715a42dc4df1849a30841234def9af6195a6f6c0e31309373e2718dce9bd73754180496389c6258a6f4c4330ac1335e2f28cd69bcf11d402684f10809063622b818c9bcb19cc2778962967f01b42a0447d88ea2cfa236c47d08da01d26f1c4d111153786215817897af2f5c2c44ddf8c9a18dc657c57b195d08ce2be82329bbb01341254ddb91aa004a64ecc9d0b11207e2ec8477103d351e33c8d469bb313444434dd789a21f4a6eac20b0436004a6e9c64f047215ec1da85ae9ba307ec5594dcf87760fea6e6c5d9087d372e24a8c00993b1c0464e4dc79b8e1972647c63f191d121616a84850c35372632b8dc794f624aa6d2c05f02f523666d288d88dcf192427486e69b8b13a433247d58a421f526e1c5690b751c8e391860e9a0b11ac6824dc18c42090c1ff4dbf898a131c22d853c9b7b05d40bb8dbb805e03726dcc06d0a7d137626e887295bf101c56f4db7843a16526dac4950c6d36ce2038393086d36c633086670c9213e26d7c3f7049536b601981789b5731342c84da98a4222826d3c2b30c1936962f288d69b47124c6ba4d9d8ae23672119c2330b5d36862d7823f080135e60f48d789b3f15c42ca4d9d8776347a6cbc64f1b2d366e2eb89a29b33175c2cc4d97877616ba6cac21f0b31364e1ce8596982f305c32c4d91873e16426c7c8ad09b621d26c6c8ad09be1dea6c5c2dd0c7e0c326c3cd87108d362640387fd09b61fda6c3c4db107d3616228840f086d35f622b853e99cb1ff43fdc5210ff5133e6be8ce5099d360e290889c8a8f299c4d8854714d536066be87650ef235fe26988929afb222445584d510d1133e44984cf10e535ee31f863b107121de2b685e50b751df62d785a9046e18023b2c4df09a2136c3b247678ece136427088768ecf1d9c26a877c903318fc31e8818811b05d40bc808d03b9345e68b843c9af30a6c1314d778c9e08e42b885aa97bf175c5ef4d758b5e16ac6b9c45d078933c62ee8cf09ae308fc2d64d6f89da2a723d3c7a7114d35b62f1860c9ad72bec1ff47a78a4a1e9a6b4c8a70a42226a6b3ca7d0e5a189c6424bd78c4a2f5a6b2c6c90e59358e07e84ca9ac3178c30c48d58c9e15f431b48cf919e148446a4d5f805e023c0324d5d809e093a6adcafb087d356653d86569aaf15dc10685929aab2b8c21f4d27846615f40fc4c378a461e9a44bc5d71a4d207e33c8c368f43207c29088208f3f1e7c29085230f411e7e44b85250f3d1a1e3438658983f307c62f435d855e0d72684cd091089227e44f85211155226644c85211145354e01c83a6991f0b746474d51964a346a378c6f10e55353e0ff8d4d8ace18ec53e464385ba190c3144d4b85aa18826a4c52511552ec62cc8593074a2ec26a3c2d306dd351629287fc9a8714944564b25964a1882593cb270c41350632783229a7f124c62b4d218c9e348269ec06f03a92b465688a749a7719c46984d3988f615821aec1a706b934de23d855a9a6b11ec30b4b3785aa2cda699c64d07761302698c64b0cc134be31d86589a5b16b412083fe9a5707fc694c2dd05ed187e1c6861e9a4f19c430b4d25859a1882691c2af0509348611c85ae9a330b2468c438f871e160a68fc64d0b5134761fd802d0805346e22c86049a3308641424ad185ba2b42226c44d091133561998cd49a2f1084226843e9a2b0ccc5f34d13827a1cba688c00d001e09a403984209a1f066c1a84d0d82761cba685c00f00160372684c521108d341e1cf8c8a9a0b11e403a4d038ce619ba680c495002533fe157835c99fb0b241464cfb836a01d2513c56d0c76289a67cc4630ac133d622c82a719e933de0fb81e90b2533d613480110841196e31d865b18a533ce27384c099e30e7c62c4cef81361222676cad10cb9))) (q (ReplayFast.packedGroup 6 0x18fc3608d288c4f189c17b4ee785921c92772c1cb0abd022e221808a9dc707445d54ee1837a068c2af4ba38c7e2e8a76fc0471dbb0e842024773914a137c3b94edb838604e2160c2c1046a093261acc350c2d305e2b685e5182d348e1a08a7106b209446914701855e1c0276cc38d0a1e108276bc0b1002532c628e8cb10a2d3b560ff8bd69da708642ef859281df03bc0094c3588be30d2768c5d70c2d250622f84571741019e4a0801500cd3b3e33681769d9b117c4774ecb8bba1662764c0af01661462763c47b086d3b1620983909b0f18b46c34ec38c9a08cc74f8012808301e40204ec1854e09a275fc44f07951a3653883410d191a7e2ad809b0abd1a16342869e91df0ab4300411991de046408689848d571aac09f46b3802a1aca75ec33502ed3aee22482609d73112455e43e987d232b275bc2e506593ad60ce8148960706840814317862e0db2073c1811606039a730c64b0cc91ed6046819302e902d605a8e608f0300a406e4741820604040348007009d06be22a8387079906ae0d7885b0ec206ac3cb41af835e1ed40d48780835f06bc0d687409d67175c5e64e838ba23a0a758c02704891a9e33686208d031a9c340848d01d13abe05681009d5b067c0814d6781ea04da5ebcd670c462f5a6b3cd670cb13aae74f8e251c2d3aa601c82269b8b19246e24ea7843a3a94180866d0cd62dd42c94ea58c5e18cc33086690b253a8e7178013019a0c0a750c5ad07e2093271ac04d1c693a7e2bd83c10b5d0e162eb821d1aae2a2c2c98305070a00dc06680129d3b18d431784c49d371d1426f87d69d33174c5f34a458b22108c7194955948a27fc4aa8abd04de27aa74bc5790b553a560dd8e9386960db2748c33116e53a3e1988e8d843a2dca745c41f0a2d3a2611c82469d0f29bc1234e8583860db271cc4f117791c062b487010e0a38e42c44977807239622cec59d14550eae5be81d486cf06444bb4265888a0df41d541f784ca09840fb85c486c30d9c1b0866e9d0715cc2e34ad58c7a2b521a1c34306b10eb622581e1075939fe16f832c9cdf1b7c3974c158c1a305432c4d918ae617446c84e4d85be18a2186c2e506820c3271ccdc303f609441424e378bb619e416686189c1f068c1aa4d73889209a2673c67519cd2e5e0318b9699eb0ce47074ccf86622eaa576c67b15d9316e2f08cce8b87170c67a407d8bbe333200fc07d003d1afe2e98c5a88cf177c737411b815a046a1d7c64b0ce635ca0c3c17f030d0ad612a82b4845f16741d786bf045d0eb62ce83ad08cd38d61dd84eb08050b2e16582bb00e938a6014804e97d30cdc5f44e278b22355c6264e1f8bc6182a6f0c3370cdd35ce27986629a37041467ec2eb0605336e04d8b1097472e8c32c4c35854230a2593cb270c2d2c662b88c34945f013407a84eb0269229e43784db114d015e02b8cda828301bc0388600813f175c04f80eb8672087471b409f8bae027c19d8063043233f204fc09f01d6175c33b847b164a185c64f8591086e15cc68d40eb8bae027c23d86770c420b5458c8e811aae0e7400980eb145e13f2075c5d70cee188416a8b19164a185c0e280cb09ce3374551845f0282387c075842b1ce238d430289a30ae208f46ba4b198cee156c2b181b9154528be33b847b0c420b545928617145e14c422c8561087605c45e34a2f9632389c03a409f813e264a514c4cf1479264e2808e191479249652689248da303e42638e4d0989111e3278239081703e419140ef9c4a38e204fce810bae355c04f85910c6218cc2ba80ee813f3a042eb8d57073a027c318863301df36a400980cb1c0a051405f851d01de03ac207853e831303b4191417386820d62099c2c10bea186a04fce810bae355c1ce80130b2639fc1338de10cd604cc24d81450a3a10ac211840f164a027a099c0a102a23a0c0b984f7099e14e409989e1147628bc4c984470312143409f86af0df61024205837d0b6e28a46b98a3e8267032c05a8169026505ce741866b019607ec368817308620a0431082431c5105ce06580ef1ce2125c21d8e1f02e611bc23f8dbf00ea2a64160824d05561862368c13b017638e470c86d09d07108c2108459175d378674085d71aae0e7400980cb1b52126c0a28de10a3939c6316862f017d1b4673886d09d03175c1d28d949cff175c6ab85730b22164c1d28e490856108c2088e7f013f396470f807519f60b5404f4e7f858217c430d4e7d8bae2e9e19a8ba69cf7193c11c8d749cf318cc31583209c7708c40fc46d19c761b4273bc335039605ea73ac1a306a12e7628b851d173a067403a4e738c9e16ba04fc049013d39c64048ad1105939be2bb82110b25380e0c8814e8e1f05ec0bb80af0e1d218e01b80dc907b20f44314db5892a0e42670c6511b6932d665a8e028dff31dc30e4225844a1bfa345c56d0d15275e1738c0084eb094c13a49b98a562f9237ec9c1129e09c44f2410b821623cc37e88ec936b09b41ac49438c9a338249ec66b02f500ee068803a926b24d44eb894304e226e249ac93504da09cc49e4935926a09bc4da4e6d9c4a3192735c6ad0a3639a6228853e9b4718b46d14e05828a3812733c29b04c931962498c6497a72f4c62b4e6585360a842e34e6385360982730c19901fd27ce4f9894704e626f272fc199016a03f272ec3711cb7066c0a74e598702) (q (ReplayFast.packedGroup 6 0x176c59648f58bc23782479c337042a2dca476c33105ce3a4458f836e91d30e0421048d1839e2e52444c25313c9217e3d480c71009134e2698d7f09be222230ac615128a24dc136893e8f7319a4336836e8edf11d421f476787de10fa3acc7590ef11d860ce814e8eb3332c3b7474b955a14fa3a4c62d0c6a0c8237dc67b066a2ed2166c2cd06dd04661d183df123501e608c80788de3179430545978bbe165a1b9c373027d1b9e6fc812e8dcb105c5b746cd9a921eaa35bc669086e1abe21e86a58122019234ec5e11c2516ee319862b063d10262f2856d0b7501fe2ef82191345014e1568c2a8007110c03f850d027e1abc36686fb0d3a102400180528c2b18544ec827113751856139826f136d0a86150861505b11a661988acc8d2b17ec30184590b951a4626888428247048c07f46138ae6165a304c09d0c11143e2a0850f0a262efa308c5d3174118261508b108c0f002c02745bf8c2a12222d1c45d079904160cf81048a8b09041b644dd816e38f225fc09500e912ee1c18c04896b115c76c44af855a0d52033c60900cd12a65dd8e7e894b2cd426543ed85aa188404b824e87470e8c48a83d914a10e8e1e883d51241010e26e8e2109c2136c3b7401d8b4e0aac22e801d079a06bc586401d803a169c155845d17c22c341e3401d8766010c00e84a5092e0e8c1188012874711dc76f42b786022b3414ac03501b100762d3801d0346010c22e82ab0c0a173c1898f1907d60fbc08885bf086d07ce3db852311a1076626f88a28117176c16482e280ab34bc378808a808711dc00e80430b4e117415586050b9e1884169834c808719e41a6401d8b4e0aac22e860703e60e1c5f081af0dce18142e785bf00aa007433586790cee184c308804301f630bc25f89c6822f217c1a08838822b20dc1a0885c822312bc252863681131f3c1a087c680cf022415b40438b4e117415586050b6a06bc5f083870086065c03385fd01d2013414283f3022200fc4fb8a35137e2e2c4f0411190b21d9a033c651179e11a408b863503e20b9c1d08c07087e0764127805d1989010e2d38be1079e06bc1c3817d0086044423481171dba12a4127803111e626744d089a7135624c414a844300cd04462d382ab0bfa03a4026828507e626744cd89a9133e09b401f40438b4e06bc5f08387055604441f983ed022e303c2fe800d03e201341808781008604544b881091309045608a810f12b9010e1428d5b1b7a050c0218767037b1d641a08760822f011c23441118b4e06bc5f08387055603a42348edd049e0fac018843e81d317f41274079935223cc088897a803b0aac2d381f3035e007403c8009047603ec1738bce80f30aac2d381f3070e2f840d7801d1c5e01e460785fd001a2dfc18280d909d603cc0268137032e06440de8be50f3d022e2b385a280f30e1c71786b680ab164c64083a30d2a17f2021c7490a421d2a00ec5a703e606bc5f08387003a068425484b5097611dc3928241080a0e8423489c6803b07cc2d38be100aa0074392403f9d361f8200ec4cd0b4e07cc0d7801d01f63a745e7401d848207cc22e84cd0b4e2f8430a8405047a0aac0d786050b7e05f46078009001a07c4215801d01e604dc03c8cfb01bd007624f83cf01ba007461784bf0c6d007600e896f125223b44b4896b12ba02141388111007d0076021893913be278c47c801d0a8a022a021c043120e23fc47a88e912160a54010827100fe110c57e4043802e045c021868f0d221a9434c80e9125a25f413887b880ab07cc1c3845d0b4e0aac0d786050b9e2f843038477103e3b9c392823d048201541f584af094a12c437289c795b6303a372cbcf1c4a10fc02f833d0cdd01561e7840508560e8402a823b0d2b03ec234ce25179d0156006805510c6037c07981b5026d01564a689e100aa25c203cc0f30269015600e890900f2010434886950d321b9402a8271138a271c22184689e3303ec783c65109891d163a2878b018e1f0a0f9c5a7055611740f983cd161b0e2c58686049203260448041f38b4e0aac22e8f0703e52e2e0448b8a83e7169c155845d0c0a172c31981f304761ade07d8bce8d471a8c35b4f1580f200fa74bc381074d17b62f68e969e2706f42ae44ed8ce213b43304aa5812e38a242cc82d0682214a333c83106822162276c4ed08f619243168451154a14fc0ce8bbe89db13b443a465f978a0cd406d44ed8ce2173c31086671e2a197c04a802d1546013c0ce8f1309d9197e2e786710c2e17b432f8f17945628dc1ec890c83630f640d84f158ce2173c30b85ed0cbe2fe65158a3707a2288a32fcbfb17f212ec32f44ed89e613b429c4f13882e147431686609e23002400883a69e1f0b4c1274f0d84720932785c2b30d192c662ee8b189e1329d436a8a70950717845414f078b9e1812363c62f0c6616a22ddc27504a616ec3634f058cd619824eec5570c4125264ee89489e0717744d14cbf8c5e32fa780c67917893bfe40f8aaa9dfb193c77e49998666266277ec2390b5e18cc18f4efb8a9e2a425d8c5dd17613be6008800f05e13bde10a8cf49deb003c24c8eb58a3a3ad428b4ef3908e14943ca4ef19ab2317a777c5250f453bb6207852d0a2d0b8e19b82150509031617180c505f11a6e34d87b88127024c6104eeb84521682642c195179d2f763848bdd19093ba61db84c68d83) (ReplayFast.packedGroup 6 0x2192650cca106e92bfe33d833515fd3c062ec8f009e6b17946d34f3388ea0ffa62ec52b18b93cc610e8cbc936b0d044da8a70982b18ec60a4f2f8cee11ec5ed4f2d859236b260ac5e518293aee1578dad8676018c2f0828c98fb0d041ad49f5935218c45d9491d84a2022a2c9c0371b5906c60d889f5124515de2e285cb054e3aea23fc2a5020906c663e81b1123911be237847f00e9079e2bb81e70b25375e6eb87d69e5705ec794c66d087d3c4e2738f128d9713dc51442758d9609d2793ca5514be0f4453348318ca2131c2d8863501dd1d6631e88308e6f176c39b40ef99c203ba269c4d30eb134be31e8dc88917122c422438d871a34ba792c63713af126c24c8012913b148c44e438d871a275a791c5e10edd3c862b181970ab53c7e2b98f1d9cfe2f1260bc63b182d165e2b9859694ef121c30e429394ee230a0f2c1e50526095a033c1e500cd3c6e2ea858104ba171a621c33718853b5e53f8aeb063d2b5e24d80be940701a4038848890ef14a443c471795ae1c5c43b49e994ae27a42db8a4e93db00a476b44c5892613122ceca430b3a27224acc57f083e1732137c9ed12b209bc5014f19829a32247174f078732391277ac09d09113b9e33b847b0c4210ec0478ca89dcb18bc31985aa995310ec65484368b2f08642cb4e3b84ba160471d4edd80920912308c4170c212d1e1778b469db316040fc4ccd8cd619b41648219197a1864335866d043233345ed846719953b1e02684eb1acd1b5639786d50cad3ade10c82c91b3218642338cbd17b6332e2188cca9d3f14cc78c46a78cd61a9a710c33b1c4238ce71987ac9d3718cc31880f9017d20ce32888329cff17e45d04833898e1d2415483a288d3389423447939066148c3c94e3d8412085c0094af59c7a1e5a234c65115ea11a234fc69f03aa157a719c5231141388673f8e2109ce0cec19b8e33018f1eb43bd80c7101138ce19b8e21099a38cc56188089c6738cc46347ab8ef21eac06388069c4319ac73f833b1c4139fe19d8d4280ab18ec02a4e3f86823ada71ec3410f2538ce19d8c031a8535166a2878c9a87350c3d644c38926130a713c2df188936ae31982ef1b55130e26185169c4332245c7852b0ab611d42614e138a5634da708c96d134204244bf44c389262f945cc84c28d6b0a3c35a4da383362e4a6adc4ad17322f92082c62f0c6a35ca05bc0b702093526319862f0c6a11240f78ec10b55053605d814c906318fc4184d19813635224dbc64d136d32262098ef480af0cd402b4a498c622922222c44519112c8e1af8b228b7f02742df4cb98cf63b92468c5e11ab5120e24188d09237193448d42a1813a0a82091c193024501062ec8ec6802b00540204cb58c9a3a7a4cdc65519690fe61fc899a96db17445b64ae783322b9a5cec493173932b61778e3e9497173c719422f853208ba524c4991b451106003844089af1d8c26b49198bbe346246ac2ed11a9244e5548cad087503a6074824c922306ec1b643db8676398a1b2c35f06ca19ba1e9c513154d0e8e3168cb8823304641d183db07ae0f4c4894119823224441f083dd1231244652483e31221046608c8a4a9bf3177423a839f086d34de33b8d369b2b0d046ca4ded866a0b440e383749bc3101439e84028e97065c3a54ddb8ae21bbc2d482ab1afd3656172864497e319ec19a8bf10df535fe22f86008b3f0f442cf4d5b873e33326acc2390639304e1a08eb702a6304a6a4c45300a534f626c8dec92fb08344be4d398efa114c68f4a5b8cee34e22cfc5670b3d046608c8a5a859b0ccc33c82cc80670e9c019843a959307fc56448e793ce254413789fa91cb238c47385e511c916fe22985be9a5f3a8c06a8acc971b2e3428d4d25973a107403a8d038a6e2a12680c5790afa09a2665cec1050532362b9809f18e30e7c6404c57882e32c424d80d9006e00bc35f4bc58b961714153860290cb19ec5e247638ec61dae26a876a8ec71d8c26c8864986b30d43104c2f806e0e9a615c09903b9306e26380ad16e1303e1228c07855208ea602c331060218bc61f4663860218bc33141cd839a2ed2309c5d10c25189e0ff87090da6189c2c44bbb8dca18c45df4bb9834214fa5dac2d106e92e562568b029717031c3ca43ab81320eaa5a1c67506620dc259ac39f1d952c7e7838c5701f2306a474c45711d12c4619c8d02878b2e041e24b0d8012003406c4afd80d634f256dc00d00222ec41d34ad981ae033c6574a51806e2d8251ac03316c121061a0884093ef0f5413246f382ee00bc0ba42658de609924f1c2311c2d2786129887693bf02cc68045458a8a0c724ecc235069238422aec5310aba113c26449c785ce275c6ed49bf859e08842cb49bb9c5e18da48ac64d04722b6470880f50c6a18cc26284c716ae116c0d183c100ea390c14f8045122a09124dbc4eb168526ae2e5842b051526a62e98c8c934f35642c6499f8022098413382a7195526762c086e4933704ac552497d859e16524bdc5d9178d25be1a081a9174525ae7138d57059e31346ca496989ea39822f8c6790bb634922f7c5f10bdd257619b8e2f060d25161988308927f0cc47488035159924e617380d5060924de1738bb8926306a4638492d867605d2494c3bb124308e42d6491b8af60f042d44915806a00ac09a490785ce385a194ca1513ca0ca44ca48f98592)))) (q (q (ReplayFast.packedGroup 6 0x18fc32a8e771dde1e7c32b872d0e1237447df8ff589f628f27dfc3bb1de719347df4dd18aca18cc6e885889cef133426986e7877619341198c1a8d7b0d3442c8a148917122c42146459c5e3fd20c2cfdd0f3e3bcc31f850306820b9432c8ba30e5a1cac36f86d914e238fc0c2830c8c530864162824e8adf072c73b80af1d790c4611b8297828235fc6b1422d866a070c37341e18db2038c322831103c20a5c11686bd0cfe15bc24686289d8b15ec1da839909323b1260dcfed15662f0410d8c1a9a67138c6994d2d8cf6072c7f486fb15fe11d42b083b507323b346964ff79182214c64c87e29feb3a8c0068dea92d708746268305060203344b54fbf98e61df26dbc1a317e5313631982e905d631346db4da3843a2cd26b8c1d11e762d8e5b1819f026d251610d80d5128934ce249852b1a65208633d81d108f91d5e41084df0ead207641084d110392be60e88138941f0ccc1628bf08d5704e40568136830b2be4187818502ae02a435586bc941b114c3004003941e2834509898f0006251a537c24714de0a126b5c3f11ae106660cc816b025d208e19e8c388fb3208c45787d919322122417c63b105d23765d6804d09d63efa242cc77090920de21f81af1ad5186646e883683b307643b845fd85a6093c12685fd05560aa430c48619b46066c070c0e106051f3e43087ce9fd33fac10d820b1fd1334602f8cd09fe7340c2498e051ac53fc60d184ca9fdf0ce467a8fed060e035c60dc9df18353fb631a82eb16e13fae19c8b7f0612035c7174fe9867238c471783029fcf068c0cf84c89d430b4c33c8d4706ea06541aa85f5046e3a840994fe588ee01345f58cf505d20bac10d801307320ed41ff4e8780d6075a045c08b042a0b24743482f8c7a18fc4174eb78bb63ada7d1c2191b5922967d188a49fc7087467a4fe182820d527efc52b09852b4656881fb1e053f7641085250f213f6e3cf814793ae051c28e4fd989aa222a7eac3371fa93f3e7e78c3a91bb217446e87e91faf094c7844fd5842a022c6a483009fa70d547e8c06b046e37c27e7c34d199e06ec1aa85f517993f362708770999b32bc2d54c0d82520dc22bac5751819246666689188fab1f543eb4c0d873a30327e5c0b101b13f26018803502f53f1e67d817a8ddf15c4377837f1ae93f161cf8de68197389400980ed01962b5a4b5c66d12d53f0e33d8a809f83275c28b4fbf87fe06bc21b4fbd858a2bfa7ddc8a909be1dda7dcc21f041a004a7dbc9a31aae087c0094fb5873e11d46fc8b6d156a0fea59dc3711676157a6edc3490639063e4d186691b3e32f42b18561031e376a7d9c4db11513ec619c8bc69f5f2df42b04ccb8a5e15822ccc4670b3232f46654e1d8ae638722d1c5a30c2d3ba62758ee89f5b0d2c078831c9f5718f444a4fa9915a134444a46918d22211a7d3c5d7087d3e0e0d784388da319443684e379a1e02fa64fc4691ce917c6764879e859b38dc2f88d190599076e036807103b531b664f8571073a39ea562cd350bb231b477348f98cee23e239ecf8311150d3e240867709e22b145d6834f0e79354633b8d350bb211ec6a88ee698db178c6364fa5958238727d1c5250f49340e2498d029f4306dc1b846198cf21ee430c41f783ee17222d4c5f3078616a27cfcf9d0645378e63581ff0e8936e60348db89147378c451408d9c6202327cec2e701fe02b41814f9b8bb23b9a7ccc05900e928d621b8a35087511ce23980749f2f38c40bd4d358cee176469a4f958cee2cb27c9c4731ec2337239bc2c90e6d3e4644a84d90ef50f1622783c49f1f22a429287a89f1b38146de4f8b856e2c347c4c0f9106134fe2958d3e9f0f2e042004f85873210da0e9c1d305a20db27c1c4d90ee12cfe3278239031224e44e34483967e120a0c4c2ef03112b5e0a28ad69f0334141ff4f7f995e3c927bec0ed02693dee17386991eea02b41914f79995a394a6cbc2391b2d3dde118820b049524e610d89389eeb37547484eef9dde228a7b9c4951bbd2ed60e98bb49ee302bc06c4f6f958e203a75dc1fb1d752f362ec8bcc9973065438f81d6965b17645964c3b8662351a262c52b09892fc633d8c3a9083072c5f88cb8903717dc2fc8074902b206c4208814803300643884f6d8bee31e422a8ba090370d0440d4f6b8892099a7b4c2531b853d9e285898a835306a46524f6585720b1c03a4a8f80d62a3a7b1c19302053d86036807103a9380e70181789ebf053c75e4f5d9c7a3d127adcd29158e3d660fd80c106b93d5e39a81fb01821bac1aec95f06ba36b26e3cdc7101d3d1619d8f449eab067c2654f53812a013a7a8ce5f0f6912fe12384bf04953d3e54c802702f510ce0378071033606545d284331d9d2ce61688b389e9b34dc61a85629e5b07ec796486980c20a2a293c52710d11aa60fd892a8a4f14943cc413f85ca38fc1a08159030e0d6c0548157027e1aa42934f4b83f633527a4c7990a46219a7a3cca900ca002c5534e99866a3a6268ac5e11a293d067a0892a9e8b1784031828a8e031a24380860c806700cc21b4f4380c605e27a0c2750e192d7e2e984170dca17242bc8b5e9e7f1c746d34e8b93ae3a2c0094f3d841637542bf8f248cbf19b432f4e039c0605ea718c0d71c61335e05680fe89bb137407f43ad8ada335a1bbc37707593cee1988f398cf607441b84f378ba6) (q (ReplayFast.packedGroup 6 0x1cfc3ce8791018618f40f0432f8fa2136c3eb42db8caa3fd20d2c03716cd0616757810105d62f02028c051065e06145f48c43042a0b145a681ef08fe0914093836c830b0cbc0288c4301aa0cdc32282150a162fa431786351dee23cc2cd81a5078206142738cf3098e14cc2988b770be601d20d2c051065e3bdc479859b030a01441978c4301aa0cdc32281a5009a13c41da8d38834b057402888f3065e01fc77b8c4301aa0cdc3228c890f261d647ea834d17d20b6c32b87330d120efc12881a5113a1ea20d2cef7188603545f48f19034a24ba1dfc6570e5a1b7c53881f307e623020d2cbe911ea310c06a8ef70bc23c6419b8645042a142c08f812b0252155c2a881a50be6041403a8b4d081a0efc1578d6d08c117ce11b82b9048916a61cc876e8a17178402d8c9a89bb0a3414582b904d1130e2698a3c892b08dc15c824687133b042d6432f80a2085419b8c4317d235241978f4500162d9a197c5e1066e35244348e2e80a32c64028413389ae045627e8a3c80a3014408a81330d320b4c6678eff1e1904ce08a805107120b9c3278239063e0c8c0cf823906a22c842fa813305823f446b58246822b01441978fcf065e014408a8495099a139c3ac86fd0cad125633b847b0bb23d320cccc351a6d0456028832f069a166c32a81990eb2061467a81fb1fca133c27b8a47022a0fc66e488c083330144197859b0c9a061419c8beb01a633d431982eb1baa16a465a8237047e33ec7e3817503323e62197c051065e0cc46678d47032a0f166a382d31d423f4a197c051065e0f1469a85e30eb23e4432b872d0e2a18647fc883b1ed21f1a1e2c6770c9a11ec2ec8d35165a04cc2f98b370a66296c5d2819303223b9c4dc8c33156a1254265432f80a2166c32a8185065e134c27d834d07e10cbe32a834d065e0f1428083f190b2291a1e2c64d077608cc13385d908ee3fa47838e3513c90e361cc83a113750cbe3268655099a010c3ab81d9077618fc7f682331fde07ec10d8a7d0aca15a47928d6880a3014446241599fae1f7a028c3f100a2193c1738239064605646638e1712720e241988e910d32082c08f811d02ba0e345b081fb06620cbc35b81cd00ca10e41e2892487130b9c3278239063e0c8c0cf838917862c8408e824487130b9c3278239063e0c8c0cf818912722cfc6ea8caf07121c842d9432f910621fc697887882bb057443a415980a20fc4173864f04720c7c191819f02b20cc4748893f06923e7422082b7065e36a4420846d095a2bb2197c4931bbd0566173864f04720c7c191819f067e2c845ab815903f609dc26e8f9d0aca1d8c19c8c9d0f06217449887b684ef0b9c3278239064603e46e58dd482b32f0c714824480a30fc42cd887500a205643ac82770662057432b872d0e661c24344832f0cf62fc40e88f3b055e2fcc30781a319f10cbe45984c311821aa467a42778f42057626a889482b301441f887650caa21d427e876b0f42230441683310eb2195c39686df0d92142c33d88c90f061fa407182e504a60564197833f0df60dbc3db82af02ba09da3b2c05107e219543b284ff0f420cc445988c1105a142e3ac8dc9112a1dec0fd8d3d1d5e0c22028c0510a16139c46087e3105a094c7858853066225145f88f3b0c8a2fcc1e08fe68a1701441f8887500f220b431f86570e5a1b7c38a88b311821f8c172825313160cbc203850b171e22823d0c82d0efb18fc7f946fd8e5a373c416407989c21dea028c3f10b3601e46c784c306722fac0698cf50c660bac0fd8dd500a20f0477944c3830a09e63cf8331011b2514644864480f319341f886550a0201e40468fe900220f0460d408d80f20ce41f886550a02010c32682791a06124c7b584c305b60ba41758fed078238c40468e2f1baa04ec6d2805f0cba077439680990dbe24d4044832c89870ce431b857b15b20c1c7a88ad71ba901e61f8864d0b3619540218fdd0c7e195c39687090f3e124c777850110ea061464483311ba2130c31b853705d20bac71780fd1baa0c2401b89ed0ef601e45498a1e8dcf2ad447484ca8a6b1e7429188868917086c01b830887e7195c396856909161c9a13cce350f421f5431f86570e5a1b7c38a8279108a35a213ccf091091014671a8e1b0f421f54028863f04f2359432b43f18caa14d432782391ba61bf41f8804d127206247bb801287e30b9c3278239063e0c8c0cf8f9d0cd60cc419c8b5706a22c840ea82ad1e1a24841f883f30dce28f237ec2e70c9e08e418f8323033e374c49482ad1ef60d42373c4cd0ac6134a29ac6e70a6a34b47f486fd0efa08b602680d304591df632a8e771fe91bf61da857b001e193437e8d1f092a1df40a0845f1ac514d63738535009a2fac31786331fd20ed41cc86c70efa114c1ff45358a6a3fe44164173856605ca7fcc7591f223fce32b8f678e5a373e36f8ff68a6b20b43738535118211d46e783930c7e307c45945359b520ce432683bb0466340c7f985350efa3b143198ad9011a0c1c0a28dd4908b0b9464c8253065e3d9c4224e358faa094c6b446e78d7a0cc437389450c8a0ed419889450c8a38d42788fbf99121e7a71ac331128a19140268d398732100237ec64d1a7238d2373c82d0d7a3efc373877b1f2222cc460863f066237240fd8ab3061235245b38eaf005e261c37e80e30fa51b9e27186e69f7f) (ReplayFast.packedGroup 6 0x41c2a188b30c7e196439687350dd61b7c09f8024868f098c6a2826310a600640838eef0c7e196439687350dd61b7c0128525027f148c09f426384c61ffc42982630c7e196439a86eb0e5a1b7c3698f5b0fb1098e0a888530032041c012863f0cb21cb438a82631fae1f0a012c63f1b923bc401286590e5a15a436f86d3158e07f46478395091a123c59540e5868e039418742e58e2a0bd20a9c3411c7e054c5d14229966e18720f0c6771d6d063e0d783fc82630e1410e86331945029e23b8cf1073e175c46e4023838a13c40988bfd02ea19ac23e4019803220b2002c63f0cb21cb43698ac70d82008416e8569183e07f40118727018a148c1bd8683000a124435c84d5072d006600c877a8047008432c872d0ad2307c0fe8727014e0dec5808022821f19643968715031d006642980190c7e196439586d905ca0d04187810f1745063e2b48c1f06ce29f20b0c4130a39056604f84771a0d04561a386b081d714045b840b99916396434e4019803220b2045c5e11a4501f63ee88b5136a2fb200cc8c10c7e006402883790cae1ccc344807d0d52214a03ec3790032014404585df118a22ec38b84811829006600c808b0c7e02e432a86570e661cd434486eb00fa056408a86fd0ae2193451e80db12e603ac3a28da7194a0acc53985e3034e27e42318d9d0b56140411e818e822b00640ac8655147a045406d89730e8a0584280833d12f5045600c811502b318fc32b87330e061cb43698019011602e410c807f1c4207840ac88bb11a208a20acc0eb158e2012075c85f0eed01f631f86570e5a1b4c00c875b0fe2259c3ca4019811618fc32b87330d12214c00c805101d61a04045837910a6006407581588033214c31f83790cae1cd4375872d0dbe1b4c04580b90caa01f437e8a3d0bfe138c2b68d29158e07ec06080191b3d1bf631f86570e661a24354c8c50d031f8c79a88ba8bff33c4280407d90a618fc1bc86570e6a1bac39987030e5a1b4c045821900fe01f47ad863f102208a440645db8a0228f22cfc5fb147d0de653a872d0dbe02e40458ff7043201fc71081e18592176c537408b81161df208ac7ad0a4a3544456408b83c204541bc808b0ee225bc3d1408b94ea1ccc19b8051011623142f08cd90e010de608a81e100a218fc424884b0f2a195c39687330e121c0c3448c5f06f220fc045859f109d0de639687091256317c01287330d12212c1e7808b109e196c378852306f1045608a88b286bb18bc7f683b31c5d078631f80b90cae1cb436986df03c20d743ec863f0cae1cb436f86d30e12127c62f892b072a15b664c87c286bb21243e48d2b0fe1078631f86570e6a1bac39686d3017207841ae863f0cae1cb436f86d30e12127c62f892b10120e560128569158e07f4647837b014e1a0c24885091c7d0d763ff8d29158e07ec060835d18d5078631f86570e5a1c54369870910921fc43ad856918be24ac4b3839303f60bd43ca41158c7e0e5205cc115017220ea08ac0b9022a0144426882f0cae1cac36c87751b2a223a08ac0b9104e195408a80b9101e18fc32b872d0da634a40fd8b35017215b440781e1115d15b605c88270172197439a86eb0e5a1b4c40782dd109a33b456381fb01820d743984481855e094417140eb8bbe03aa05cc655022a02e441642639b9215a41b38ef080fb01fc10c833b00fa177c233848114de030e14e823a8173030c3bf80c3017229d439986890ada01442ff8891111a3cd460b8c1504c61f4a2ffc56d0172030c7eb8f09123a1f4a2b6c0c314ea1cb438a86d30ff234a44b381fb0f3a15b459a888a8adb07ec31f85691de23b541c982f50fa5098e12882af0ad9030e05c8a750e561b646ca877a8173195408a8817108602e4061875b01c6261c080810317fa3abc006806f032609a449687cf13c902e613180b9130e210c071875a817304040818bfd1606003400780b900de01c41348ca70bfe28c22b6c215169912066d78a3c84c70b6c39b848104c6206432b872d0cee1c5434089870d52038c2b688568d5319dc38a875f0adb15b42ec8acf15891a060818b0303263372131c6770d52175c6ab868104c61d6a354c6a904c61f2c42a8ed50fe51aa63a8875d1daa1d0a131c0e3130e040c5818eaf00de01c44b98ba51716098a340c7cb04ce22221cac3950cad098e40787510f82038c129898704c627922d0c9b50fcd098e0808103001a01bc13142298ada305c2f28c1504a21684157828304523ac22cfc5e50b3e1bc232fc67714ed19062ba8bb08c3311ec6e643158a663c4a05bc315016d17d62eb8a44815702ac34045f384d625522cdc6511d550ade17382b68ad718c472844958926349223fc01b13ed0fce0048ada877f19ac32f432f865e1f821d6c641075908961128fea83c3197439586d91daa07843e643958e5a1c54384856918be24ac1b3c39303f60bd200cc54303f6268c3368f4f003233fc12742f59e8a16f45cb41e18e9e1f146ca87e482c70e542b58586803305440d3817b02ea009c72f890d0032261a0b0c0db12e605846788c6a82c33b5417a40c380a2036c1b38973100633c432e872d0e121cac06d89730b3631ac49581fb05ea378c24a80c302c2058c0ad89ad129e07844ca42f581b625cc3c6816102c6056c4d6894f05ea26521b3c65502290bd657e81e19ec20d9a061c2f50042))) (q (ReplayFast.packedGroup 6 0x1be21acc0c90caa0d640e886ca86b303241ac815d14790d6610a820b0436032432a833109ee19ec5f88f3b04fe02dc55b82fd019a0d641098865085e15847668a3086b30cc432a84f71e7602dc0668bf1057e0614028852510ea194c2fd83fd0362155c212835913d20f5418745258662195427b8f3b069617ec2928af71461149621c8ea30a3f103403a40c986ae0322268c2e703bd1316327831e84f709ec6bc448f889e3bd2246c33105ce193c18f834b05ce193c7cf448185ce0ff65c08012842725dc1c08213074d0ebe1568fe0872f21ec43b887c816f0c0c05b812e872b240c4424385849a301c1b7437b9b6e15821bccc0f06dd0d9e1ba8cb906dd0d6648f88fb0b6e249a19bca4d192d0c3e5308a590b6e27aa183ca37121a0f7c51141858cf62ed2071cbf306aa3a1c1ba40c981920c1c07184cd1562135a071c307061e13f433d81af0662038c173864f11da0d2c11c8f9e81c706144c287791126038c415430f918a311c2fd8cd914850c1e36684f9153d032606481b3118d0a562fd8a4283670cc45f8867b075e13cc33182431ae1032606486cc8303117c29f40c9953e19d46988c470bf606042fd81b30cea0cc414a8ce7181a0dbc1848c2501921ef43508996852b17ec0d986750662098c3de828f0d4228e4232879a851f3bd467783748367311c2fd85250303236433a8107066230fc3178ab3060604a4095811f06ea26bc487898904fe02040c089510d6606ca131c0730d9d095e0d18b8900e60d5212ac51f0f3d077e1808303006a077a110c3bb0c9a3fb426383010606125c14a41af91ca167a0d6c127142106a601b8c2f034b003c06c4187834a0c220b9c65109ce03d426241599f6621c2020c04108422a9c7c941158e121c5462f8db31be5043e3f488df03521e0a070cc01195e390a055cdad1e8a0a6c6b940a788260514009407d9b5a313c645869d03d225dc7028d10804b095464340198eb6137c4234005905a006431f8005004a01f405580a70cb21cd437587dd026205cc45e40ab800a203c03e8585109a18fc32c872d0da634a439a86eb0dbe26d4070407d800a22bc0128005014e02ac31f86590e6a1bac39686df0e12014403e40ab8032041c0028025014e203c360863f0cb21cd4375872d0dbe168431f86590e5a1b7c39586d905ba2b4c36080211daa07f41a08e3f14e20c34343830f030e0a3c12b870b0d86159c0558e4c804b009431f80a70cb21cb439a86df0dd6056400287ba81c318fc32c87350dd61cb436f86c105ba2b4c010834114e21ad41ac4025800a18fc00c833b014e196439686d30dbe0384031802502f1038606080d31edd029e002884c804b04ec71f4005822a001400c8e21021e06bc0708005021e029c42980250c7e196439687150f5a231429188a1171e101c629807f117500962f08e210c7e196439a86eb0e5a1b7c0128d4481c3043c0028e21003206b406980e0835b214c31f86590e6a1bac39686d31eb62022087c10f10a618fc32c87350dd61cb436f87ad02b338fc0ab8262821f214c0878018814f18fc42986590e6a1bac002801902b2029c04582210f161f5c0d68c7c844318fc32c872d0dbe3262053c019014e08820acc01910a6088400281310caa38840ac85d90c7e196439a86eb0f5a098c0d381ad060e139c63443078c7e196439a86eb0e5a1b7c3fe8025804a1b02131c85906b5088611081148117176404542218c7e214c32c87350dd6001400c822109ce31a40d38c7c844300640028853021e38842ec863f0cb21cd4375872d0dbe1c2477780251255043e31f86590e6a1bac39686d31eb6043c77b87fe835f038406a80cd137e0e7432240e18442178418380e10c66364a070c221060e25743198c5a81932e4c070408b89ce31a423d8e131a6e073c7a3818c800b18fc00c88530cb21cb439a86df0dd60014064808b04c60cdc7f181af02b90cde2ee83370442348a131c853000a045445985e1066e18fc32c87350dd61cb436f8569004a29f2045c655011625ac267408b8c7e196439686df011632646eb408b8c7e228c2b48a7d03f6196439a86eb0e5a1b7c19b808a8193032408ac63f1ece1962064c0050c7e214c32c87350dd61cb436f8337019208842ef8d228193001442983370bc218fc32c87350dd61cb436f88b31b9200960fd8d22800b001440440238fee13543fc4005804a001431f88530cb21cb436f86d300322b1c01180c91f8a098c3ce84d50f31032636081fb06cd008e31f88530cb21cb43698ac701821b040fd8025000a1cd43758019020e05440648f5b06ce150c011811486cf195459a84ce822b0d1c08a8dfc868f224426a8870804b20240028853004a00620d7c5dd09e233c41cf8df908ea1dbc0d78afb07f9009608385850c7e196439686d3158e1b7c6098024822b18fc32c87350dd61ccc3448ca51b4e0acc53980870bd2179c08a8686840b1e743d283a90f3103260028019014f1954053809e804b1b0431f86590e5a1b4c563802105ba1cac36c86df1fae0d0471f8f09061e02a40f182050d460322002c853003200940028808827f1fe426887fc800b18fc32c872d0da6041c0028ac71146030409f80230c7e196439686d3158e1b7c3d1826382b638fa09fcfd910d500964298019068e098c01285430c7e196439a86eb0e5a1b7c09f878c804b) (q (ReplayFast.packedGroup 6 0x6fc03a853101b2003c1d38875075e1ad426443af967a0c1a1bcc27901360de416283ae86f32acc317863506620c2433d837506f22d4c1e1c5a509490ebe13c809b057e0f0c1b183af09ce04dc0798556875f09e41e182bf06620c2455982e91cc618cc3178f371f96002c13c809b066221844dc8c030e3e014413183af08421d6e51888be87870afc19883091abe2acc13c81850c5e18d433d809b06e22d4c0df84a500ea0f0c59e872797c2122c21c4279813609e4390c649187d1bf639380c884f309e4479872104f2026c173893f0d323a441988e8d04161bf47d282b7126e241c07a834b10c208f43288b6101de277c1c7851d0d6e36fc54b83748dfb026c32882e706623a3449f8b610d32174c37e866e8eaf15fc3188645170a140436846fd8d6e2f842ff86fc8e8717ec518472184f23a4413b809a84f33c0413c453b914e22fa13cc2790e421d0c3ab428f97c2113c29d828f091219a4048843c8eaf2f84198824f043a0854105821b168a1adc1c2474384f2026c19883c10e860c2418182eb1ba91d0e04d82790e421696127803505fa082c1f085a504991c8613c8331091e1c84184830304fe0bac2458439070e3752390c2790e422f8415f82c51abe1d0c10e821b168a10e45018b3c8e4309e404d83c31dea09e404d864d06622c6443a875706022944105821b0e4202da3abc09b10ea09e41e08331091638bc4a285e886f30cc41bc4279866209e41808303006a1d3c4c94751808628f213cc09b05d618bc31a827901d51d3e7df86448e8b2394521446188c201d23a1c24f057e1c7a39fc195049a0aa41aa46db9afe1b6a20dc41b12191cde1b687b91aa91c9e5f98b428e431404088838b1d451c7e559824b05d208ea38bcaad04c60db2380c263155a2d0a37ec2e70a023e2a37ccb53152e132236dc64d195e16ca245c48b1c811b3e5a98cfd01f91aa635489568b4316841d345e98a0202da19bc33712490f8e2bc83e192863dcc00940b7943e02dc1f083dd124502de48b83e314a5026e19880b70136179c2f441cd8126073204dc0b701361b2c4208aff048633d427e45579d220d5205bc6cf17ea026c2ab86cf0cea02dc27c86fb15fe0a7c1aa8b110867068c21946cf8aae026c27b867b016e13f22abca9f01361ae442085568d8723f450083d913f91ae60698eda816f070c06980b68d6b15640d844af895e1732359cc230b9619a458987b88d6309341c280e9180e19ec29346a987c60f644a9429195520a42166c2cd18fd1a8e5548c27176d1a8620c8074891b08e4246469584a6305a343caa9087115b613f8b148aaf360451e45278aae0db208cc39514d9026e08c83310a4e0c245598633013618bc17489ed082a15b2331c241197d15b62b68527156618cc04d862f0c6a17f62e985768adb0cc4293830902322acc3198029013618bc7e58aab05d618d41628a0f06da30b45df879e8a4f046404d83310056090c10e820b042a2bec2938c21012615b404b8ca08a4f046410a8afb0486026c1988bf10bfa149a2ffc4150c8917f60d6821d0bce0cc41218bf1099e13dc024802b0ba617f42ff861d874e0e0421d45ff94ce295421c83d11552297a2fec48908a632ac32245bf957a172c2e6866900a60dd2153c539054d15b61d383810a8f174c655857f03ae172a240c5d519a9110e2b6836c82330464221813288e719ec59d44438232026c33a8f371b61106e50e89808273135c51e4119827204641274183846e0c6c03a82630f7104664a281391d222acc71782e905d618cc04d82c5057e398c20d824b180a08ec43a84431ae2060c08c8aa90b4e173220dce5916dd06ce33c8be28273082c198813917e206cc365431b903608dc5d0841b00e906ce33a8bf5188e0e1209cc1b308e604e40e88a28827311cc0d981390cf628a209cc09b1e6e11cc09c82fd043a04dc198837116c60c6c528820b128a1aac24081b3099e249429344738366026c221cf3709ed0a4661385cc836706cc293809b03660cc44a286450306311c1838df51e2d060e2df8caa80f729ac2a3895b140a299c4e889b10306110c148807a872f1a542e3435988361712153c3971475075e1538260824f2e142e340c9866219d41ba409b86620324093809b199e07365558308837700dc7e5412991ee27141ec89c2824f049c06483310136024c5d5409b825206ec09380c918760b4c12682a90136186c0e686db10e907362d38c268137065404d847303ad06ee09380c909fa311c5fa85fc8253333c064412781920cc40948127035b19e41988243035a0dd41b78acd03760734257861a839b34645e6412981920d6433c83311dc6333c0e681bb02522e4451443598cf20cc4181862f159602dc0dd81d109ee0d6205bc331016e0dc2093c309024e2eaa1bccab305d20de21accacd06b101ee03d8af08bd319d461f8db10c5e061461083008bcf0cc454f8c3f025618bc18140c9819223022dbcdfb117d0d6668d81348193032432a8359026516861bf86da8b3f003c00580d88aaf01ac2ab456d84c6280c38f84888aaf01bc0eb435981920cc41ac855715662dcc18482e9024e01442b6836d180e091a2b6c3310aae0c245b9812b0caa0afc51e84cf0cf63cec77083548aaf1954198824317e21b2a1acc0c906620d645598b7305d20144127824b057e08ea292c5dd073a) (ReplayFast.packedGroup 6 0x91c53f80d3180e1cda069c6330c5e18d411b80d30d8d03ae559862f187e03ac0d6c4fb098503ce26984fb1c6a27ba075c1ad0056061c559807706620c24317863305d23a444f680eb058a0afc12082af008e30fc62682eb0c6a0ecc1ae84cd07f20fdc1c88407081a12fc0db8d03044a084c07942258cd210b472e8ece842737bc3968715039b226471a898b1ad106b60158ab300ee0cc4184862f0c660ba44f680eb057e0b141308224830f0cc418480770056011c5b340eb876a198a03bcf0f049e00ac5598e9105d20bac1988309057e0b1413080771fd603ac38f411d87320e42079c8e5119e230c306871d022a22fa075c2d1057e18bc61f86330c6a0ed436380d309f634e2069c297103606dc07584cb1542034a075c28701a70dc433484150b95026e3178c3f09f501de559862f187e092c74882bf0e3e2acc17482c504c200ac319833100ee13ec0c384010b4e302403dc0510d9901de74882bf0e3e2acc01582eb0c6618bc31a833106120eec68f829700cf315c3cf4031994e0952015c02b0062026c198818500ce2fc427381d10486090415f884106122acc5bb8e9d0aba14cc25f40679842013c014830880870a0c14685d51ae500ae018809b093e0cc41ab804300560c2c7488699127e0b9c3288243047e2aac1b6890706460cfc013804f154a03e4479820b00da01dc6f584bb157a03bc13b8739170231d42bf807b01a60c3c4f589cd14c227fc2f9806681a7034c1e88395110627c44e982b5140d034e4e58a4f045e295a03dca69139e298c1178a5c8057010c01580430062026c1988fe90022003c03d81c30bce034c67a8fe31dee07ec121823f06ea0db42218cb50cd22af40ba82631cb61ce44ac8e45072603cc70c8a6d01d62392079c4cd0e8a03ae6bd89a7116501ee7f4800b00620cc40e6804f00d601a4168835506d9010e667803106622aac0e681ad061100ae015803101360cc456e821d17962a1c3178633008604ac08e84c709161652021c0291f9500ae015803101360cc410a8be9058a310c317863305d22aac4f6837506da19a4123828d05c6098c603850b004e302c1e0812b1fcd00ae0188043047e090c0158afb01360cc403d83030c6a18bc1758e2f196a03ac10980f315121c9a079c26301e6132c0d1826e81e703cc09284c104df322429e421386da244454d812d098e36fc5f08eb481d700c4121802b06620734075407b813600c40218721041608fc121802b15f60cc41ab8aab05fa277c1ba836d0cd209e4315864d10ea0c54083804902560334751811d04262a241de8be1183a2d1439c85bf00f63954197826f0a760f744f442138062090c0158afb01363f9c2648a91066e084c6544337867e3c9c1c8832f08ae302c2f983d704dd0c563268afb154a013c0368315034a0f1a18ac8750c3a2fe213cc031008600ac04d820b13be0bf4198827902563a8c08e828f9702131a13cc031008600ac1218aab01d70db4570804e80872acc0188331061200a471782e90c5e18d4555809b0086091c1b68c0705522cbc1aa83c11fe1010e559803106620c240148e2f0c5e18d457d809b012a09040278cb50256047474e84c715221c9a018c09b04f200c402186fb06920d2c07540439e0200c47478042844b174c1cb4043806224fc173809b0ca209e45b08e91198e3fa413b8ce1170215fc5fa804281070e544fd8a2d121e2894519808308fd04666e88898808717ec0218501066e0462018c27900621bec33d8fc3086609e40188aff0df60a7c04d80eb8662061403a80b78a6211b4576403184f200c41128331043a1492018cf0104f20cc4018830301ae2fac18a809b0e42140443a80b7088633bc549844f0df102de2d080b680630c5413c809b066203ac0e180d319ea1ae40978375127a12b401881751c5e38b42098b9a81d70ba4175862f0c6a09e404d83310e4203ac43a848b0bd2113c147848919de0f040488f9686f718cc31786351b6a132c209853c86f329fc35982ab0b990c56169831504f22fac04d872113250c561bc82fd05d618bc13c809b06620afc1688c3f062a070c09780f300ea31cc725437985a609e45bf862f0662026c67a8309019e30fc18ac62f0c6a21d4021850101d6123c2458a1e84f30c54747831501361944173827906f20dec191833117e208e415b8f371f490dee1988bf109a10de604d83150ca209e433d837906c623b21bcc31504f2026c1bc84e71acd0de632882e71d220cc40ef823d06450c56198827912f60de413c867b01360cc418a8bf106ea06fc367837b060618d431782eb05d2129433d809b066237541e0838486f709e418a8379006a0cc45f8867b06ea06fc367809b0416277c1c2864d07850c5618a827901360dec2738af886f7026c13c83310606061415f837905d637541bd8363047a32d4612867b075e219479b846d084a2e7c0cf810b14621dd21d7c5610a662fca1bdc62f0c6a19ec1988f3b06e206fc03a86cf077a129218ac379006a09e404d821d075e0dec1d38865001e10bc5f9831501b10dee1bc83af06c60cc413c867b01360dec2738b3a86f709e404d8379075e0d8c01a80d9001e0cc417e81df057e08f433d8c03184a21d44328f3706f61094236814108362dec028875a883716b43a1841b0f110ebe15f833104f2061410e80350cf6026c79d837116a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc0e58fc317e6066c0d18de902ed012e271835c806300ac40f803100960cc4181862f187e130c018804b0662026c181404b866200c418182eb00961a6410d8e2f0c5e18d4015835d076601dc131811901c62fcc07e823706f5038e317863503463d5203bc02b0662012c1058215043a086c0188699060638bc175835d01c618bc1d986330c6a01dc037807301fa0e341bd407780ee08ec09382d1048604740758e02824f0ecc1b68237036e071c28f8db481d70ecc1cc8db5084e0ffa03bc3b30b5e01dc1888d1e81c718bc61f84cd076618cc31a81fb01d62af41318119197e1ce40b2826312b2049c65b86691eaa038a08ccb2f0552383c26540eb987e13341d981fb023203ac14b8d1f02cb1b346bd818681d704641d9807701d5046615f852681d709841cb86690f720dc41688aad0d8a2d2426540778b5e29fc06440318056207c01840678a7201da018c03102c203ac015804b0416086c0188067019e04641a481650696194410e82fd034a07342c183b3070634141fd41cd809600c4105821b05fa03ba0d2c04b0416086c0188067019e0bf40b6cb5101dd03ae015804b0416086c0188067019e04641a481650696194417e821d02da0c8c11f80ef16a203ac2c1416d805612b42588e2b16a20e3c2fd8b9b1cb62afc682846082cb365c2bd8012823300c43288067019e012c17e831f047e046402580310ca20bf418f823d00ce08e419080cf043608741058e2b16a2160c1c1816c80cf00c4033816197ea06b208cc20b00563dd425d8f86819310545b7406780960874018865105fa0cc40ef832304720cc415b80671f4900c6015881f006101ee6a688ba80630464025820b00f638c4109803105fa086c6d4816113ae08840b2836d0192095c329861f0a2d05b630f87b906da05b421e411980f60464025820b1c6200ac1d98031034a15ac1d984130449069610d820b13be38c417e833108261ab428b816b02ca12ac1ba83830cd210f208cc119153e227c015811900f6012c10e8215041638c41d9856b042607ec0f681a503990466015811909d2227a08cc02b099a012c10a820b00f638c4109821d03da37bc3968709023218ac117423787ee0932117c4cd039b0ecc0e68225873236d20e6cdef0e5a1c5420381cc8233012c105821b13be0bf410e81190c6d07b6025821b0416277c03d80cf170a1c6401582130062085419881ed04c62af439c8c0883db0ecc1b687b916a606dc11284c903da2c3c1ac4225876608bc1fb897706f20932109c04b00f61c640158ec5042508866be8518842700ac03d8c470096086c10582fd019e1c641da821309a613ec6578031042a0cc429c822100a201da110c3b50442089455e823712ee1acc03784ae846f18b41da822f882a0e42112c36d0f7206dc0e3881b063616b2110c3b507063682109c9df1d8619341f18311123501ee025821b01b201ec018879f0e2e3b243a58b8906d901de03b8a3a834b07646a6877280f7012c10d820b00620bf410e81fb00560cc41b3867501b2077c007807b04421e7c62b8583016218e451e86cd03b22c5c3b941879dde37243d340f391ca239a03dc33100620d9c025820b042a00ac03d80f30d6101ee198803106ce19d4025820b04360bf41f1807a81e719a457d83f907ee10fa075c3b301e500c60758031153e130a0b0c49902860582018c0eb009600c438c82d1057e13ec61f862d1b52061c37e807502ca106428e4187836e2a140d18b42830701d41d880f281d7012c018871905a20afc121802b076604740758d38823b340c3508b9c81d7012c01887190436082c4ef802b07660afc12182fd01d601c4079410d86d63af2079c3991f0103ae266804b0056371411e8cb50766309416882bf04860abc10e81fb00ea2a340db80f301a603ac265862b0c72043444f8def0e5a1c2444c8dc917da1e12075c4cd076612ac31b83830aca0ffc23180eb1bde227a086c4150b9903ce26683b3093e0f3c2598e2b070631d42b2857f07fe118c0758def11ca26cc52b892714ca2984040801b04c903ae39687330e121a242c4860f1161034e48689ad021a261a018c0eb0062034c0798c470e020f32079c1ad01d700c416882bf00560edc03a80f3023900c602580d31baa082c10d82bf048600ac01884010806108c7ed8d0480630cc407584fb0cea00c43a5825706e100c602580d301d613ec61f862b188e375405780b3184a1c045468c09006103ae07584ab023b012c06985f11ba903ae02582bf047a0854198821d01a6375422080b301d6086c16884cb0d8a2fbc16882bf184a04747e58ac10b9219a46db8370823b115c03a80f38a6e1e7a075c64d0b5a132c22f8b5a81a7012c10d81a480970cc47488ab305d2012c66782d31876065412383c5180d01de46d88d30a522332025c04b01d60cc418480770056011c6d68b66809703ac1988309156618bc31982e91d2201dc4f6802b0c6a034c123804b1d8a08ec603806f00e60db429f81650a31012e075824714fe00ac0c38ab30c5e30fc0698e9100ee011c17482eb009608ec60380f305561ee4093404b848e0cc41848ab30c5e18cc1748e9113da00ac0258635046e0ed4363818319d604720c1c18318f206dc1b684150b7d034e0158ab30c5e3a440c380eb06620c2431982e900ee27b4023804b05d60ecc1ae83f907ee) (q (ReplayFast.packedGroup 6 0x82c10d80ef0afe18c4266879f1d3e052c5c282971d35046604e821b023a00cc0648f910ca204645fb80cf04f104660d3811c813b00c408e803301923e4426682e717862dcc5bf8b0d0cda167c112879f052e036401b80290232027411a824a852f001c05980f90da22c7c64f8bce844b04741738b7f034f069c064c0c9044a0bfc06a40c9844a082c08e893900661334566866d052e2e140648dd4844b047449c803117862dcc066866d170a0a9402582310496091c0248224854b08d47328246852f03b413a81350c5608fc025831d055a0a942e34291882e3ad2143cf25046222ac0fc427581da062411f813483170c8c5bb8244813b062c04e4033823a0b9c0198cc706722dfc13a864f0472350418f819f04ee3e7213ac11d05ce00cc5bf81fb03ae09d4459427985ce3cf213ac2750c46327213ac6571b921cb43848bed116900ce08e82e7006200cc32782391a82014418f819f0af22d5c5d4881b1811069e1738c57082e0c1410581270c6218ac5df8bb3173209d473c40339c6600cc087c63b117500ce45d8279006204740198657021e1cb43848bed03f62dcc3368657021e1cb43848c83072623143998689034e230213cc031023a00cc32b810f0e5a1c241738c57082e0c140fd820b0b121594093410f8e6a1bac08741a78de22b7c32d40a988be2f12019c11d12720b9c01880330c9e08e42628d4100a206240cf8b5710363332019ce33006202a432e8033118a214c32e87330d12060c6d387e28067322401885d301aa105c33588c510a61f8c39a86eb0e661a246528a73034e118c23e8032815302a47774115806224dc48382351cea343c5f240a9823a197439986890e5a24e40548f8f0e9e060c3d3866d0c16118c08a42759d722d7a054ceef114a319c1c980a8831f063c21b42659c7e0994538426f9b0622a2132c25102762eea131cc770cbd095e63984171789046601b802f0231043e3db810f10b909560f7838882ab05543df42378d5223aa117c47b087e3a5c6544229984e3afc30b40eb8bde08a2071cbe101d60044071402d805a013a116c02d07ea352c02742259cca0b6210ac61f0025084e0648012840f2aac335866d0846158c2b0812b031a14ac27e409d813a093a101c5791cfe308c2e540a98d7e1a9455d409b81d602a42bf809a83db113421e418b95f62a9421f409d9abe0b6404e843e8223160c08840a997c203ac1c583bd178901de1d984e300ed000e0c5897f131e02a400140018406000410341d79fd207362bf80c9933e03220ddc85b068220d20d2ca0d07fd0616035806d0c05038e2bf80e280ef11d403b4183918a3364460416589ea199208ec03110b200c41a68a1481ab04742ff80d50c8a082c2a3411d843630c2061c24f0186092a06ac3090602035431a862f0c660472093c5d316de075c2e2411d8bfe17f208cc4750ba610fa07ecbfb0ac103ce27c85010c922b2a075c3c718f62f8403981f681c7173c52585c480d301bc03482d881370f2c72b829080ef0e641fd4031806201dc410802a811b32240094077813600c41988077198e023204dc03100ee331c3cf4077806200ac4a283310c8a013403b86b9191200c40158077009a1ae43cf4077806225141988645005613ac04d80771911026e018802b09d61e7c03bc22d0055014e2bf80c8809709841cb40318056207c1988031030a00ac0298bcb18861a64184830303f6086c317804b1c5e01dc61f806501fa0e64644847508720e1c1fd84cd118e1d640794053866200c40c2802b0136082c02980e30df62bfc718834b0692090c0c140e38056014c5fa809b05fa087410a820b03f60cc401881850cf615b407e8267056e077c05980e306960d2403a84711dda04742b18bc906c635fc298845b124203ac7c88118823b0cc402982b70062061433d809b05fa077c0718349069601d40598eed005611c45fa821d041603f410a82670ada086c0fd84cd09c6123456081190fd63f2c18c811d087208dc45f82af1186102445c411d91ca17ec0158349069611c433d84570ac20d8c4734119933603ce1f881f281c70dbc11e831c80a70cc401880770062026c10580e3066219ec121836f06ea08540c28abd04c6014c0798f37085228c446040f3866200c433d809b01c6090c1b78263042a08740158a9504360364057800f0ada03cc07e8ac10162194c4dc842108ea10e207ecf37006103ce018802b152a3cdc02888c681c700c4198867b01c60dbc39f837481d703cc3f540e380620cc401582bf01c603ac15f867b1b6e0dc42aa8e01185103ae33d8473037e31ba071c09b043600c410e80e30056138c0158a950ca6036479b8ac10161038e04d821b00620364071836317e6068c018802b0cf633a2071c02b043a2a5411e82bf055e08540fd8331030a19ec1b881bf0aa6156403a8ec907720ffc2d683930bee014445f81f30b161c3413a87ea813700c4198802b15662dcc317863300ee3f2c023824f00562acc319803106622dcc31780771f96011c0dd867b0136038c1b18b3a81c70afc33d8371037e11c4202409b86622dcc018802b156618cc31780771f96011c0dd809b06c62fcc0d18031005619ec79983ef0ac1026e1988b73006200ac55986330c5e01dc7e58047057e06ec0c2867b06e215640df807501360ee438f409b87fe00aa03bc67b0df6) (ReplayFast.packedGroup 6 0x86c06c849701363e92023c00101c6047417380690c9200cc11a803118062dcc023879e80d30004034811d11e634ec0eb85fb0306290a034c0011d4e047447982e70c96038c034893902ca03346988665025629447bb80ce80d3035408e80e301ae000432582e71d4e03cc03480c881c70004071811c81ab000406b80d500d21e7a06ac0d7023a23cc000864b1a76174c07780f31272035406682ff170a007403d40f389f23982077c00101c7192c7828acc81af047404580018002231a04dcb0d0b3e19442e980d9052e02b41908b5706a2068c0328bd101360fac3b340c98b3e2c3406440cf842a1ada020c23f0082013a059cd0f0e7605da04ec2ad0139022e32586730cc101a608e82e70062192c69881650cd6077c15b8acd06460c84059818a80a314640d08220808f124c3358c61013a356c5e74037846208d40714033823a0b9c03d832305fe077a00fc24d00d22c84192401d846208d40254001800223cc08e4001803a00047988050800300740198e8d0cda2a2c00e821d1b46011c0198e8d05ce2dfc5e1803100020334098839d006e0b3c7198655006e350c00f862d050d007e01b8cb1002610ac103823102320912000c01d043a00cc5e180371b46011c746866b0cda0b9c5bf803101b202cc0568001194608b46a88e79058202746d44001803a08740198bc3006e0b9c5bf80d9015a368c01880011cf22d5c5c18d5c8003195400e821d00662f0c01b82e716fe03640598047161a099c7b8839d1b463a34335866d0b0a0bcc31b8e47192213f426b8e33196214646a184230856081c2978563075624d43e886c3025208dc00f86850001011e798801c8067007410e8031197a001200ec033003a014408e864f047217b2020cb57063d0076019811d003a03dc06785d91f6211ec2ec82e70062022c02381330352167c586814b0081033e08e80f70ca200cc2ec82e70222331c5fb8339019e2dfc06b8deb0416277c08a80f3051e03bc07d8aa5058211ba08ac5d908ee0e6463a8436822303dc01985d9003a0474088804701e619441738031030e2f0c08a8133043631d41c186ae830f167c58681a902960a5c68b802f01b104ce32882e7022a03be63a8a34808f17641738477090a04cc23b80090742011c76f80ef07fd04ce654865105ce019421f8399022a2c344ef80d9029602b4373411597863e946ea4111823a0b9c00e80f7120e08c40a5879e81ef00cc2ec811d0caa03dc266811118d23e440e281cf12720d3c032822e8223133401884d3099e331c49c8477009a2eb47bb8de10732076c355801281ef00cc2ec801d01ee19dc5678d5081ef0b6c01985d9003a0474663893901ee0d3c088822f05aa098a088c065011e098a07bc11d198e24e400e82e71336195c0c3872d0f4e1e7c77781fb0e2a15a45e180cd011a08c403d862d0c5632c42de81f881df0ecc08840e38ca20b9c0188939126e03d473a80ef13be004c1c584ca8193160c671401d822a0324019811d0caa04cc0d3823d03ae29fc11a821b05ce082c077857f0c62173c01880f705fe036400e80e3033d03de0d3823d1f2a08d410d82e7041603bc31885cf159a03dc35380e301e62f4c23781a10b6104ce08a80c9023a1954019813301ee0bfc4bd81ac81ef11dc10d820b05ce2b343538baf05aa08f40b685ef01ee0e8c18e8b23017d069e10d820b05ce194407783230afe03e46ea419f959a0b9c077857f0b9e00c414b8cdf0eae15444ee401d959a194417382b703be0a5c5e78e7506a2132c1f7801d0c35045608e80c90066195410d820b006204540d385cf02da03b40c48e71063a18ac5ab819b157a17bc2e34115822a086c1058235047a08fc0cf81a7819a05b20cfcf95159a19ac353872509ee11bc0788134822b0b9c0188937120e03d408a8235019a125c71b40c9819204741738b7f1786315c719407b85ce2dfc1918b2900f5062e11a809c819304745b98bc305ce2dfc0198031127203340648b8502da08c40fc818b08f61e7a0c5c66b0b9e2ebc2e183ed195105b65c28212822b24e41738907046205b2064cb85050e18b4658841f083a004c11881f904be027418e8b7701e22cdc122409d9a1e39d428c40779dba01d2019c033023a0b9c01880770c9e08e46a08051063e067c2bc8637013a3de425c85b30bf20d4204ec0510472193c2bc8cad05ce0c7c6a0819f198e385c03d8dd51ba6057203dc2e7063e00c45e18b21031501de01980c91f22027403d81d91f9a3fa403b886a80f70474173809d16fe07ec03d409d813a047401980c91f220b9c08a820b1c66052e644858318c90456018811d006603247c88651013a13341738bc316e62c342cf866b0b0618dc632879f022a14cc25b8511106639d45e741158d3e157c07d8c848193047449c8033099a0b9c08a8651120e03d4064823107fa20c208ac11d0066331c08a879f099a052c0ae8939198e120c0d3806508ea0e647c183fa834f082c49c864500260bfc0768c4a829700c408e8033013a331c08a879f12720b9c5e18b7302960334009815d0cda120c03285a8822b069c08e8115198e00cc1128c891ba9089626680cd01da312c0ae41a7823a027449c8cc700620b9c5e180cd011a052e1188247023301a47338b210b7607e2064c2e7019a09d4182409d83ae0464018811d006603247c882e7013a))) (q (ReplayFast.packedGroup 6 0x261c51b810b135a028c04280e6862b2bfc07243118df603960638972816b0efc06d831d016a046c07242978c5a0a5a182c45f168104e61828bf502710c3e0068007044d0a265fa8d8109fe28f20c0cba916420a2206cc0d91c1a0602186c4231cd50b561998e9306da2bcc1a482d4840f018c2f082070e1e322c28581ec859f1944167430988ae158205bc67b15fe0aac15f80b716710c0e6788302860b2fd427e430388ea37e42ee839f106d0c0640f82c085fb00746ed804a858331b416042fb8bae355c740857500250bbe2eb8d57197a3874724897716d9087e10f82fa8583175c6ab82d30cf23acc5ed845305de181463b8e4f046a0b0403d8df085f708e465a8e25088e3ee2065c5d71aae3a042ba80ca85df15cc2fa42e78bc60b9c0c142db88260b6a175c5710aea39ea174c1cd00263ee41d2861285a3193c2b88d77047239cc22e82e9057e2ce430082d10dde2db2174c2390ae2193c6bb8cad1ce611747448fb906fe2db42c888ef0f710b9e2b989a885c72b9c66b817485bb0e741d28e2485b712647228e690a2d0b661c986be85ab016c03a42d1869603ec18e40ff8c9608e454e831d1c1616ec77e85ab0962050407f422f8b9e0b4c117867b03a617bc58e40a7989e018c6d68b9703d205e410b80a6859f0bbc20542b7866a0c743dc836d03de059c14442b58cd219b41ba428585da0a1213ac67b04e90a9605a822084eb2bfc42082ab057e09d459c41e5854a07940ce405f8742017c35f42ad839a0cd42e984170012017c09386bf087618c40c3817115262eca155c33506963e82118c2ed046207ac2248ed8854b07940d4425788c6101c57440518472095c05a80510c960a5e31886351ef1095e11c809d9a820c741d1809d1dc906960e280630d3a2ef4289817683130134000864f0472062478681211f5a0b4c16882bf1672095c1dc823312423aa40d240d1866a070c06840cf82da004c06783c10db50a3e1998239038603442cd42879aea16bc0088cc51552244c21e42578af2095a142c2091c7506765d989a90dca2efc6dc819d198509e61258125063909de2e98bb3082e02a213aceed0a5a124c576847109f9098e11c8d4084bf19546c489b7100100d601a822684af193c11c881b0b5508b668184930459091e17689e2846f09740e3421388f20e9a0c4c64f047206246e98e3d0241070676381b50382084a117c1bf1d2508b67748074844b01841d08f22843b39540f7831e8437139c48a421580de01c4302421389d603d4109865100ea3ba41a88748842711a41d9883283930d2403a41b9882a3e12075c1b9039203aa105cb85135105c61d38c2f1b4903ae2e9866b02e210ec20880ea840f018c19d895f034e05da0a3c001028d07e60c586bc83cb2e140a28bbe815302a42e241df882a004a0ebc94d1e2a24220e7c90d00d2253a0c5c0010315071e7028e8a833f018c2e98cd5066a067c38741b39a0631cc59c41a98ba6095a0d3c0af10c5062e2c2808d028e062c0cf83350bc2018c1628cd5189e07ec12881a90e5a1c24495880f05f603040bc813b034d06a632c863f1059069e38486df12561cbc407419f838e06dc2f08063058a3354627825b00ea10445cb869d08d6336c6558d52831702340a380631d7a062c4bc82c5189d062e0c581468337002426e418b858a0db20c3c5d9174d056e0d1819b1f1903460688da482af1d4c26f87fc82a7174c20b89a902a6206c5e24153882e050c28d40e5815a36f2052c67b0ba62a02046c001011a051c072882d0c7e325432c872d0dbe02940a98852814b023431f86590e6a1bac39586d90e5a1b7c36081fb192a0b7413580050ba616d457a8d8b0f2e09945388e3f1a461c2c71085670c86142405240e5811a2c1432c872d0e6a1b7c37587ef0fea38fc1a0835b02ae1e3a052c7af14e238fc18680e503ca02941b94131957610ec08fc061074d0236000808d028e17841998809023e0b743d68c4503f60b1414282510c7e325432c815b1cde1cb208fcfdd1012051c4168a0f018e3252046c147101202343d3883b0c7e04c4649408d866617840b28e33082e2f5c0fd82c509020a14285806104b6097404689d7023e2ecc03a89411b0a0e4c63388a482cb1784631414b866606ca0a3c8091daa1f8a099c4171f3504c65078730825301841d086be824308e46ee40d7971e2f8406b40df8312037a08fc007028d0476004897c81e7174407941198cf63eba08ac5df0b3104462ea89aa81ef19a421940f380e63c7a077c2ed1b55038e3158189059d036672c8fc08077017401d40d78ca231746ad8d3e81ab0cd40e18374819f0f8400986350782132a066c07b048903260e5856f1ebd026e1228317025d020e0e8836c80f70db4090831c80f3105c4d48bc508be01c45c640698d362daa023c667102a0ea408b4041916e22441d48870806f01e443a403393ae271a018c3991521007e1be8c1108890006000811d003e193411c827700f5000600f80011882191c54e866b023a0b9c11c8d41159a02b408f8e52803f000408e8e61000201a43248acb0066047447981d700623a9c19c8b7317ee3fa466382e70016003c24f84e90082294400f823d18ea2e042fd80830bf6060c624403380d204740718033120e033401b4033808e047417380e3000201a43248033046a23cc5658ea70062) (q (ReplayFast.packedGroup 6 0x381402e8ef91eb901766a18067013a00ec702864700ba02cc10b8f7e81673d146a1403b816600ec02ec2091a4d00ee323833b007615ec05d8145002638f402e84dd0cd2198205dc63106762e1c28e8c4f032e02fa01dc33b0c6e3c9405e805d042e164c37a86f3050600ec0cb8c2a8167191c000833b0c6602cc178814501623d0a059c6330c8e002410481f1046616ac182814117fe3d9429f8249077635bc027409d80ce350c2ea82a3013a191c2bc8f6d01661b942ea80010676096c12e80bb1e4a085c07840bb85e202ec34980b119f6381a078c33b000e0174178828d0c6e30a405e8176816702742bc8d4301e603c41638152813b350c04e80b301e203ce10b8209038d03c62ea833b051a1ca402e82368167350c16380b30c62105c4fa815308a61a72059c517150a10747b2409d8baa350c19d8063082e1afc34e80a908a218c40f2812919de15fc0b840679a8603c42ea828500ce085c0e389d703ca192c11c8a9d1eda02742568bb880cf350c078833b0baa018c285841702121afc24a869d01660fa40798067135227d473c81a11cd103ce2bc8d2081e303c46a1833b0bc2018c079818100de02ca079cd4301e607bc11e8c4e81e7082410b8d4313ae018c000833b063a382c71e80b908262e5c28b8e0d07322a4c73480f50e1d03c63258d430676018c6d68f4501560ae40f780b31b0d038e3388b691a860cec3f140d58aea3ee432040cd8bba33c44d1821f05d501062ee864b18b233c42b883a505ba18dc79281e71491008e323864d09f90086052807f1d6e086465e80210bf6000406d80c7030625d2010c2191d9601fc4688bd51c4237d42ef8aaf074a3b4c3158633197a119c0528eb70002198401184cd019a001410e89e5138228ac0f18041000a197439987030e5a1cac06a820511761c5436983a910de1fdc6298ad5018a148c01040d58aca03543d987b101c6179431d8eea81ab1c54369888d0c76223c3fc8e4d0dba314c06285070043008400f40cd9c4237d4471887311260ea451540239c42086465e88d100fe3b2c51e85b71bea00040668023068e0b7c51580d510f222341eb8c150bca28dc15781151485035626a84a1144e21b2066ce210b6e238c43988930752230c2f285fb14c102fe2078f64816f1a745a58516814b0a8c031833b0bbe086423384dc8107341434e407b8c6218cc05f404b89ee28f2008c2a31b22000402580151c3a0ba4000804b002a38743288bf50092002400882310106129c3a8404b809617446ab4077967201da025c0b700922fd416082d10d4617442b982fd003a012c07680f1069203cc7328e85019a361c1b6807b029225dc11080a4816f17442b982ef13b2091c168804a8107004c7128df6809300040248015016e028a024c1d1141e020c1a583490cf603e407d80d5056a07dc09b85630ac2139c22f8541154201240998b651846093a09bc1f708a601d40248487030a080c12740fb81060d2c59c80f903a2283c1a4867b0ba604dc0fb40f981060d2c0e8867b069211b42b1856109ce115c28740838cf6074c4cc80f901f63ce40e880830cda0b4c15f81d901e22ce409b81f715ee0c2209bc60908be158207dc001002903e60e98651029a03ec0df80f9063a1d24252823508aa01d207cc0fb037e19ec0a680f906de104459c40f981f604dc0a681d306d208bc11a80f908ea37c207cc0f9026e03ec0df867b03a626640a68369045e08d419282ed047e156c25e824b1a3a05b2125c235026e074c6f8423f83a604dc0a680fb06d208bc11a84e31be108be2088b4881f719ec4cc822f029a074c1b8836d0cda0afc0ec80fb15ee01d422b811883b30c7473c8d59003904de07a81d109ce151409b414d971e194433d89990df6076431a863305da05342bb87b91cc60ca20ecc67b13322e3c3288bcf063e2b9c53f8328807f055c0ec8ed5007d088e3138f3e8423088c1088012815f05ec0bb80af0f01089e5eb8dc6835f062c00241ad920a242c28688f08247168c1ff40a58246133c052419d873e027a0cacb5d01e6308a0c9c5dd19a5058633d8b54829f182c12b85b880f301fc2b985dd0dca26a420b807904b6019c34e4139867e1ee2085c1fb0d81042612d828a81cf0f2c1e4806d0c0d039603a8b49032a1d22064c7690f0e0ea43bf40b583260a92052c925054d019e2298602802b00bc0528067079e058433d8015166a090c57f80a381b6039200ac9c906160934125890d184a279459986bb0d1e00544a7871304fd019e5fa8067051213f442080db018e028a033c0a5005e0a5c5fa806709fa135c42080db0f5625c2033cbf509fe360403382cd0601019e5fa82d100ce06bc2b9819c814b00bc052823f166a04e2052c02f17ea04e431481ad0cf61c4c5fa8303035902161628fa2805f04e41e78bf502c219ec04280a501b60efc05a8fbd04ea2bfc1558ded0692032459c84711b7600bc576800d1542116c113866f086a290c4e089c914460ddc51540a582c2150c09c8bf506ae0c2c0528349069611c418a836306be039413a82e302ea053c0508973146e26b44c380870212039a052c31102c102160b0867b02722fd411c808501b6342c13a86fb055612741898319019236ec0528ac10c6d021604282410629028e7c88970810b08d4188834b08e22cbc2a1835706160c541b18973121a) (ReplayFast.packedGroup 6 0x305c1118409118e22cc0fd864b1d4a3b5c4f34015803209ac6d488c104a6004400a802f15d62d5c5c189d4802b00040668014805f192c0008239008234c40288a9d01fe16ec33482791ade0a1a00ec01d197900ae6d48d3b0002005400085d9002200641358d43013e15d46ab8e8101963234033819d05f611dc63880ef013a05147028fa70c56103c593866b1c0e02b4571832102b6393c590861a802b006446388b31daa2022008cd43066a004433c8b68802300ac00880150062195400080351f5200bc0c4804a806b00540088239005636a46a18335003209ac681849318e606cc16780430cd2235401f8035195e16ec1b08da480870cd46f681c906dd00fe00880151b2e350c6d48493000200ac018801904d6195446a8043007e176a021c239059e193c06880f513b2033a01ac2cf000200d4122878113b201da015c0150022350c73e8cf105a1007620b8194802b00c40c588b3002233c401580310caa202470c8ad1105900466a181870022010c00080150062006400e880100673b54459401d803218ec32c872d0e2a1a2c00c88af1a9e203a00ac01100ae00046d48d43003209ac01886550ba6105c02e8033170a06a44d48277003a02a45e280b9002a1b2c5408d870a36114c62a81c3009a0d940b5809a802300c4008863f1b520b9c00c80011012017c32c86c10e6607ec3448b3500da09b430688c480db18fc32c87330d1223144608c170c16235c232888080bf36a46a1805d01a9004602f801100021fb2008c01900620044000880510021a54407405f9b520b9c02f80110529017e6d482e70bba00c4414806d00be00644138253182e20e2036c01904d618c431585731ed617ec413825313cd017e20b8d7b03521b94054851b103a094409d86d480af00c40c588b28087350c6d4801904d6178c0c1805d0066082a018c001101200c44638d43066a19d45aa4031806222ca019c05f055900c60188d43066a2f9c4634031803207fc01885d31c4e22fa018cd431d3200640ff803117ea00cc495870d0dae34a462388248067311c45a4031918200640ff8bed0e0e2c2416f82531e820cac1578138803300040588031113e00646a187e3010a226403185e119ca3d2c5eb40318066350c05d80190fc6018c2f08085066a19bc01886310c6618ac05581eb043a313c15d810d16fa02dc0a28fc901c20e3a018cd4300321f8c2f083350cde00cc33c803100e601b4038840f01061a745cb8a91016500c66a180190fc602ec01980310826010c02b86511cda085c05540578bc20cd402b8b8705aa050c1654057838606dc1b08b7d016a0adc11040438bc20cd403184930a2a2e1c0bc836102361d22018c03301761f8c00c8d43006218b431a849b00863a446d6807d0595010e3f18d43172e006425d820f03d201f41658c4e80632e5c34e85e1066a19bc33c85171c1a14fc165865118ca313c6d68449020a00e40358031013900ce6a180bb00321f8c03185e1010a0cd420b805d0d7e1a740a5804308a619bc05e86e5178a015c12e80390066275c06c828f033d015e2f0814b082e3c7434e80631b5a015c0868b4b02a502f6319862b0b02170425d8f448087018c35f805d082e17844d48f1b0b9218c4319862b04b62efc05b84bb008502ee00c8d430fc6021405888b30316231a05cc16d03d22672058c0b10032350c74c87dd066a19d45b487df01721f6c2f282948173311c00c40b19a2a006201dc17904a2343200cc03b118e22b401d87e3017e350c03181f90002006405c8f2d17ae02c43fd40b99a8614842f084db09be02e46ec88670eda11dc66881c08173350c7968bd71a9a02e200cc0bf03f2350c03180bb003207ec5eb8d4d016202e60ab80dd027d02c632e8a7b01c5006605f81f90176350c19d8f451b5a0abc14d80b1109e142c00c865d19761cb4231870919161a741c9841718be213200cc851003203c434840b19a863d146d6829b055e0cec05c80b1100a142c05e829302b23eec078c65101ea08b205ec0bd1a8502ee6a18d0919ca09bc5eb8ebb0175038e2c682d9044d037624980f504bd02fe6a180a5116502f616f865d15863d5c67640bb816202e62a685490dd102c665d854b0e45029e0008806813b275c711801280fb350c0538b9680cf33c404f405192d23714028403b80761f8a02ec14509362efa01dcda901c600ec04e80011a860cec05285e100c601740338f0719161a7420780a71eca36b41048e3d00fa160c0a2853f02f2192405840a79a86018c19d81431a062e1c0bc8e09036a381443140679a86018c000833b08d6019c03781431a062e1c0bc8e09036a342c7028e3d01ba3d14004826880cf11ac6828f65189e36b412c8067061a0e640a28e3c80cf36b410b89d7014a0cec5cb80a708260e3c71e814501621924110405d9a86018c2f0809d067601740338a031cd2381405981ed05b638f428540b380c61784052833b0846145c31686351832066c5b04067814a0cec645869d19820e042078e3d074e05c47a28dad0a16164c0c88b3080bb350c052809d1a06124c63986491eca313c6d684491ae6085c03584891916330405c403b8c8e02740008d43067600ec0f7805d0c6215f42bd8d0104aa01ac039806700de14fc1dd8d6f03ba081a033ce051c7a02aa02ec5ab0b5e11745a7403b813a019c0008d430076)))) (q (q (ReplayFast.packedGroup 6 0x21600e82f3018d020e23a81b880cf019c0a34081882e0a4421d863108c6387c4d4406d868a0d6c0bf832c80bb0ac41a140579d8e017402b801102e638ca02ec05d00af0714008403b90ea19b40e5805700da1bec57f80f700760c1c14f846c80fb001c00240779442286c286899080eb086400240739012344c3d6400580ee32f4460807d00ee3c0c46280750e5a1c54002801100e622ec4f087e280fb005403bc1f9116501b67e181cb00d9018e0d8887480632c6c36e81fb0061017e039801080bb0234459405581022b92025c4f1002100de2738010806707f417b402987520152003c0070cb218f4019865d000e3e440ae86590c7a18ec4658029119201745eb40298cba001c0ae86590c7618f467888ca800f196431d88bb0052197402f8007043600da003c3bb00fa197426680630bbe15c40c9800700960842031c02910a6017c03b807d0cb2189431188b31c661784031876f0726161c38686eb0dae000440482f91eb22f5a02fc65d099a195470c805f1b1901f600880290cba01d43f1821b006e33c44598ed5003901de32e81731a6600da03ac10f0cb1017e07a8a79126500a600886590c76197401488bb006e34cc45083bb099a21043d6813d0002133406d80c700be2582014c67b0cba133432c863903a203d44208c3d1ace1574014807d00ee158c12080971d2a01d203ec90701bd01ee33f822a80ef0aa414e836c80e70ccc0b04031818200c2036c66d086a3b3c0d3817a80bf2b9c003805e80cf23e4008406589c6004202fc761099100ce000880a805f3e4446084cd0022017c01781c518d2225431e86590e5a1c540ae8475104211f4002866b198e0694033880900661f8a017c02f0022133432a80650e7a3ed426b406582ba0044266805f038a31a40328fab0cb1019603280110e5a1c5445980679bf233c420388bb03063142032c0110caa22bc2db8fc51bfd00be02f80110caa06bc01785b71bfe331c4078ed50fba17840318475031a38e2017c56900be00bc44a863d0cb2307c53e872d072607ec172402f805e0004032402f835e017c26c863d0cb21cb438487e3005e3b54663880880cb1fe476a87d280bf004402f80670a6a136431e84d519663d240328c1f0726379a033c05f0a6a017c00884d909aa3d240f98fc51965019661b889a80bf057444a863d002213347c888c11042001442986590e5a1ccc384868900be22cc60f892b072607ec09088c10ad21c5423a80650cee176469b86191f2a3c846c2818f057a2bea032c8c1118a060c0a7868080bf1c540018df919e223142038c53117501760fd8120805f24ac00081ff0ea9001e003802e80b3003408e405789e62102028c08b0021012e1cd8c588087174c55c80910d7d010611c89c8807313bc008403589de2a7a00ac0110007000c52d847b006a379400a403588f6000c33b8039013e06740338963006a2cd201cc0391b3611ec02185d70cee012c02081e11d020192025c039000619dc23d8a5b0086175c6cd843b08ae2c9a01cc00314b611ec02185d70cee015c028843b0c3206341c084b507a6115c2c7803919963e545518b2700960b0c5ab8e43067a001441e82ff02a9014623d85d70cee014202bc5d7178d014613f8620809709f45ea40038cee175c02885590c42012c021827b00060004169891918720a0419e819d0c3101462eb86771a6e155461a400388f6175c33b819909e6175c02885911532154c27786770c42026459288971806012c0218bdf02320a046988c411ec6085459383530452075422c8f1702a205a440a800280a319dc5ba404b8086175c33b8d9b00962f6427985590aa6188408c80511ec22c9a028c04b194619dc2eb8bd917be300c02884f31ec605bc0b4807b05f50146045804b8002012c0e881c50cee0784411404b88f619dc768804b1b32014404c8d9b008608540ce81d480a30b4c025c6771d962f6c1fa824e808719dc23d8bdb0592010c2eb8b7d0cee11ec38d800101d60cf2021c57318e219dc38d8a5b1e5e000416482d309da323419e4041811e1bfa01fc4a30e8d00ee01380ae806b2f6c12185d7190237041c5812280630cec031803b1e8900be0068f88805719c46204019825638a200ac5d7112e13b4338845f18822c9a008c031006a00540178035002200642ee8d430ce22b3c4044019806a00c40088019002b00044024011802a0c2c008802b000a029a00cc0010ce2176400a8019007e094c34682af19321b8c38280350ffe35846e1403f806a00c400a830b002200ac0028d43117a203c45f85d90ce22b3a01ac01110a600ac4608035002a006464c86e105ae34ac45940358062231400888530022350c00c826b00560054185834d0bba355c13388c10682177464c82530dc21a3416b82af163607ec1398b351d9624ec04f84310ce21882018c0190056005401782b30d1a094c460402f8022214a015c5d3003209ac0158da9082e22cc2b98b5d19ee049a015cda9002a004400c885304ca1b8416b8d2b003b00044044015905a00ac4628da91a86006413580150ba6073420b805d003a08e42bc8fb70dca049c00481f5005e016421d82130d7d00be30885f70af2193c40d81530342068c193401d9b52005400c826b0002202445d82df159200744594015803209ac000801110a6230440482b304a600540c185fb1176) (q (ReplayFast.packedGroup 5 0xbe3aa81bd0951000e01a800100062bfc37d803b06c9007601789a50e22260a001c0010006036c4b940038002000c00980c7000f13cc54f40038df60cfc0608fc3008200047de801d03960cd40ba813b02c2000c00381ff161501060008035007500a60148a36806713f4339802389fa008c330403187a221d2017c3d510e900a61ec8874804b0f7c43a40218a36228200fc44f16f1000e00188e0803b000c3f540138006231a003c0031025001670288a08007007c00188d110ea001c270801d1586000c00f80a5000a0212003c77b000b000c00f805f000a000c00f821900fa1ccc381872d0dbe008433580a5002a01d403f88750002195433e88bb000e15cc2cb80791142015c0884007918a23041d68e3302e62252002c0130006234445940038022007c001801d00021f8c46282df000a001c39687330e6a1b2436986df0e2a1a243758e150dba07ec78188bb13c22304024885300da329402e8da714e6178c2f580871d061bb4128869702be2c1a002c01d000a042c416401f9166004e00981f9000e1cb438a8569028e00745eb81fb0e12317c1c982f5005e21d40fe820102c6007c28186df0da61cac18582df002205944298025006600c4341807b01ae266c7268491005222ea019c0c50f5900c6185807b0081004e00988c0803f00740fc80070e5a1b4c36f8147006238ca009c01d03f2001c39686df0da6051c018808b020e019c00e81f9000e1cb43698147008a0a1400982e10065004e0a38e33082e3224017801307261afc021805300c2275c28b8efb1479004e719801d03f2001c3968bdd0402118c01788750e661bdc0a3826b0a06322420b801300a60f941f3801f00d20132029c875099a004426a8fdf1129004e64481470bc200740fc80070e661a2439686d30142031400987a900c20202026ca1b0862252a022c01d05e600bc0fc80070e5a1b7c0a38585009a2284022805300af0944039404583f2022c08381470bc200bc135858500ae016c21f83a7008a073a02dc411050a21d4030842b03be38940768263078e2fe202bc5e10876047c21b404d8bc2322420b8130805f07e4003872d003a00bc060898c805f022c04781f90116023402b814700b600bc03085e1050a013400980830021013602680ed025e04d42788cc903b62a3c0728b46811f2084008402f811607e4517802f002213c451e4057811e022c0fc858500ae01340458107079e051c135802f0096075a047c08b03f2051c2f08285009a0044112847509e210ec7be81de811b051c00e81f9000e1cb436f86d30061022e00e81f9000e1cb436f86d3028e00c404281f9000e1cb436986dd0039) (ReplayFast.packedGroup 4 0x2c0738027000200240168a9900d60254057833b00da00ac4a4800704c1002e023804100b2016c0194009808e016402d804100a6011401f8f530046002c1e48009146e019c0184009808e016402d8f530016010402980230792002404a8019048609040228027000215640578a8307b601a42ce8075137a251c70889db04e21d3201fc045008e016402d80270082000403e854f0ab20fe404b80af009e308419d800b16b2019c020804700b225fc4f98e11142600fc505407d808e016402d8027000201f45558f29015d01f651b8045008e016402d80270082014c6458f2b1e5210e409680930e362aa400482670c2a01b4018ca090062282a01dc0470082016402d8053004600ea02ec0410021011e02e8010800f001c788402f80a60042003c20d000d000e001802e8057000c02340138056004a03dc003037501e6001866680ef2b2c00940758006045a039c003037901b6001808880d3000c150406780062162030c0030355017e00187b480bb2ac4009405b89de004a02cc4f30025015e272801280a719cc00940518c92004a026c647002501263308012807300e4009404580060d32021c051002501066018012800f0fcc02c40038022004c0038002807737d40144035801a0c3c0614029805228aa012c077004a06b2014c0291219))) (q (q (ReplayFast.packedGroup 3 0x282c4d0844b0532005c0898054801701740238003007200260928740800f0004051400380220004023800300b2028a001c0450012011c02c80070016000c4b9803b0ab205442a1807311fe25fc01e89a08007011c02c80010076153c0608863000a011403980030a0a284a005c047000e002401d855901a500260058041008e001c0a88009003e011c02d85430032243400d801c803f016c029801f01f90066020804700b2016c48080c9143100260238559146e154c003804100b600240b38063155200940104009808e1564003804100b61a1c0314007800e0024023805b00b200b45708a14800f011c02d80590082) (ReplayFast.packedGroup 2 0x1dc02880090206040401a806f059203a2003c003008e0034258806500ae002c0038a030051001e0018047001a00dc02880490cd6015c72f8aef00be001a006c047001a003e02c8010801b00bc0018101001e0034081817d00e201bc7b18ead1d5e002c024804d0476180c1e689c90b3a01d450b88ff12da)) (q (ReplayFast.packedGroup 1 0x1ea000c047000e016c001804b00ca3d8c7578001018e01844b24009808e001c032800300963ab403c8a14800f011c00780070026005400180470002) (ReplayFast.packedGroup 0 0x10c02380070096000c032810100123ab45ca805b142a290400080050a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21483 : (runProg 6 (evenMask 217) (s21483,get4 s21483 0) p21483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4585 u42 42) u63 63) u106 106) u127 127)
  have u67 := (R (R (R (R Z4586 u42 42) u63 63) u106 106) u127 127)
  have u5 := (R (R (R (R Z4587 u42 42) u63 63) u106 106) u127 127)
  have u69 := (R (R (R (R Z4588 u42 42) u63 63) u106 106) u127 127)
  have u29 := (R (R (R (R (R Z5550 u42 42) u63 63) u93 93) u106 106) u127 127)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have good : Claims4 f s21483 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5377 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z7723,Z884,Z884⟩,(R Z1868 u116 116),(R Z2875 u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5701 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1119,Z2073,Z3321⟩,⟨⟨(R Z543 u67 67),(R (R Z6840 u28 28) u92 92),(R Z543 u67 67),(R Z543 u67 67)⟩,(R (R Z1336 u92 92) u122 122),(R Z2294 u106 106),Z3703⟩,⟨⟨(R u7 Z710 7),(R (R Z7249 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1692 65),(R u121 Z2551 121),(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5466 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R (R Z7745 u28 28) u92 92),Z908,Z908⟩,(R Z1923 u69 69),(R Z2930 u116 116)⟩,⟨⟨Z387,(R (R (R (R Z5767 u42 42) u63 63) u106 106) u127 127),Z387,Z387⟩,(R u71 Z1165 71),Z2191,Z3382⟩,⟨⟨Z577,Z6874,Z577,Z577⟩,(R Z1390 u92 92),(R u62 (R u46 Z2351 46) 62),Z3830⟩,⟨⟨(R u71 Z749 71),(R (R Z7444 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u102 Z1751 102),(R Z2635 u52 52),(R (R Z5014 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5597 u63 63) u127 127),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1002 84),(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1981 7),(R u57 Z3032 57)⟩,⟨⟨Z440,(R (R (R (R Z5785 u42 42) u63 63) u106 106) u127 127),Z440,Z440⟩,(R u84 Z1215 84),Z2236,Z3519⟩,⟨⟨Z626,Z6987,Z626,Z626⟩,(R u29 Z1554 29),(R Z2453 u127 127),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z795,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z795,Z795⟩,Z1805,Z2758,Z5195⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5649 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z7832 u52 52) u116 116),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2024,(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z492 u106 106),(R (R Z5862 u63 63) u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,(R u57 Z1244 57),Z2262,Z3593⟩,⟨⟨(R u46 Z665 46),(R (R Z7058 u28 28) u92 92),(R u46 Z665 46),(R u46 Z665 46)⟩,Z1635,(R Z2504 u110 110),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z7648 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1833,(R u126 (R u102 Z2818 102) 126),(R (R Z5275 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5381 u42 42) u63 63) u106 106) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R (R Z7733 u28 28) u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1893 u5 5) u38 38),Z2888⟩,⟨⟨(R u7 Z344 7),(R (R Z5754 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,Z2081,Z3335⟩,⟨⟨Z547,(R (R Z6844 u28 28) u92 92),Z547,Z547⟩,(R (R Z1340 u92 92) u122 122),(R u46 Z2302 46),Z3776⟩,⟨⟨(R u7 Z720 7),(R (R Z7256 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1700 65),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5470 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z7750 u28 28) u92 92),Z917,Z917⟩,(R u102 Z1956 102),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z398 1),(R (R Z5771 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2220,Z3441⟩,⟨⟨Z585,(R (R Z6891 u28 28) u92 92),Z585,Z585⟩,(R u29 Z1461 29),Z2402,Z3854⟩,⟨⟨Z770,(R (R Z7449 u28 28) u92 92),Z770,Z770⟩,Z1773,(R Z2660 u116 116),(R (R Z5018 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5611 u42 42) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7798,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u7 Z1993 7),(R u121 Z3047 121)⟩,⟨⟨(R Z462 u42 42),(R (R Z5806 u63 63) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u84 Z1221 84),Z2240,Z3528⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6994 u28 28) u92 92),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1584,(R u46 Z2465 46),Z4776⟩,⟨⟨Z799,(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),Z799,Z799⟩,(R Z1815 u67 67),(R Z2769 u125 125),(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5665 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z7848 u52 52) u116 116),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R Z2053 u38 38),(R u126 Z3201 126)⟩,⟨⟨(R Z515 u3 3),(R (R Z6721 u28 28) u92 92),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u121 Z1270 121),Z2276,Z3616⟩,⟨⟨Z681,(R (R Z7085 u28 28) u92 92),Z681,Z681⟩,Z1646,(R u57 Z2512 57),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z7665 u52 52) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1845,Z2829,(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5416 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z7737 u28 28) u92 92),Z897,Z897⟩,(R u102 Z1900 102),Z2912⟩,⟨⟨(R u71 Z364 71),(R (R Z5758 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),(R Z2105 u42 42),Z3352⟩,⟨⟨Z555,Z6856,Z555,Z555⟩,(R Z1365 u28 28),Z2334,Z3789⟩,⟨⟨(R u71 Z733 71),(R (R Z7354 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1706,(R (R Z2607 u116 116) u122 122),(R (R Z4956 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5480 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u102 Z1963 102),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5776 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1191,Z2224,Z3469⟩,⟨⟨Z594,(R (R Z6936 u28 28) u92 92),Z594,Z594⟩,(R u126 Z1539 126),Z2432,Z3861⟩,⟨⟨Z780,(R (R Z7484 u52 52) u116 116),Z780,Z780⟩,Z1792,(R Z2664 u116 116),Z5024⟩⟩,⟨⟨⟨Z247,(R (R Z5615 u42 42) u106 106),Z247,Z247⟩,⟨Z1023,Z7808,Z1023,Z1023⟩,(R u71 Z2012 71),(R u121 Z3060 121)⟩,⟨⟨Z477,(R (R Z5827 u63 63) u127 127),Z477,Z477⟩,(R u84 Z1225 84),Z2248,Z3563⟩,⟨⟨Z652,(R (R Z7000 u28 28) u92 92),Z652,Z652⟩,(R (R Z1603 u93 93) u127 127),Z2486,Z4786⟩,⟨⟨Z803,(R (R Z7628 u52 52) u116 116),Z803,Z803⟩,Z1819,(R u126 Z2803 126),(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5669 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1082,Z2061,(R u126 Z3301 126)⟩,⟨⟨Z525,(R (R Z6769 u28 28) u92 92),Z525,Z525⟩,(R Z1282 u93 93),Z2286,Z3641⟩,⟨⟨Z692,(R (R Z7133 u28 28) u92 92),Z692,Z692⟩,(R Z1655 u92 92),(R u121 Z2535 121),(R (R Z4862 u42 42) u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z7687 u52 52) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1851,Z2855,(R (R Z5342 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R (R Z7741 u28 28) u92 92),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1908,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z368 71),(R (R Z5762 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),(R u121 Z2126 121),Z3373⟩,⟨⟨Z564,Z6864,Z564,Z564⟩,Z1385,(R (R Z2344 u110 110) u125 125),Z3806⟩,⟨⟨(R u71 Z742 71),Z7367,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u102 Z1739 102),(R (R Z2612 u116 116) u122 122),(R (R Z4992 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5502 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R (R Z7762 u28 28) u92 92),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R u102 Z1972 102) u110 110),Z3018⟩,⟨⟨(R u65 Z428 65),(R (R Z5781 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1209 84),Z2230,Z3495⟩,⟨⟨(R Z598 u92 92),(R (R Z6972 u28 28) u92 92),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u126 Z1545 126),(R Z2448 u127 127),Z3868⟩,⟨⟨Z788,Z7518,Z788,Z788⟩,Z1797,(R (R Z2740 u54 54) u61 61),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5624 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1050,(R (R Z7821 u52 52) u116 116),Z1050,Z1050⟩,(R u71 Z2019 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z488 u106 106),(R (R Z5851 u63 63) u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1232,Z2252,Z3572⟩,⟨⟨Z657,(R (R Z7029 u52 52) u116 116),Z657,Z657⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2498,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z807,(R (R Z7641 u52 52) u116 116),Z807,Z807⟩,Z1825,(R u126 (R u102 Z2812 102) 126),(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5679 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1101 u30 30) u54 54),(R u102 Z2069 102),(R u126 Z3305 126)⟩,⟨⟨Z535,(R (R Z6819 u28 28) u92 92),Z535,Z535⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2290 u106 106),Z3665⟩,⟨⟨(R Z703 u110 110),Z7185,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u1 Z1666 1),(R u121 Z2544 121),(R (R Z4866 u42 42) u106 106)⟩,⟨⟨Z859,(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),Z859,Z859⟩,Z1862,Z2864,(R (R Z5373 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5378 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z886 u20 20),(R (R Z7725 u52 52) u116 116),(R Z886 u20 20),(R Z886 u20 20)⟩,(R Z1869 u116 116),(R Z2876 u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z5704 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1123,Z2074,Z3323⟩,⟨⟨(R Z544 u67 67),(R (R Z6841 u28 28) u92 92),(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R Z1337 u92 92) u122 122),Z2295,Z3742⟩,⟨⟨(R u7 Z714 7),(R (R Z7250 u28 28) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1694 65),Z2556,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5467 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),Z909,Z909⟩,(R u102 Z1951 102),(R u57 Z2939 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5768 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2207,Z3417⟩,⟨⟨Z579,(R (R Z6876 u52 52) u116 116),Z579,Z579⟩,(R Z1391 u92 92),(R u62 (R u46 Z2358 46) 62),Z3832⟩,⟨⟨(R u71 Z751 71),(R (R Z7445 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1754,(R Z2637 u52 52),(R (R Z5015 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5608 u42 42) u106 106),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1986 7),(R u57 Z3033 57)⟩,⟨⟨Z443,(R (R Z5786 u42 42) u106 106),Z443,Z443⟩,Z1217,Z2237,Z3521⟩,⟨⟨Z629,Z6988,Z629,Z629⟩,(R u29 Z1555 29),Z2454,Z4771⟩,⟨⟨Z796,Z7548,Z796,Z796⟩,Z1808,Z2761,(R (R Z5198 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5652 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1072 u69 69),(R (R Z7835 u52 52) u116 116),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2030,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨Z503,(R (R Z5868 u63 63) u127 127),Z503,Z503⟩,(R u57 Z1245 57),Z2273,Z3594⟩,⟨⟨(R u46 Z670 46),Z7059,(R u46 Z670 46),(R u46 Z670 46)⟩,Z1640,(R Z2506 u110 110),(R (R Z4839 u42 42) u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z7649 u28 28) u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1836,Z2825,(R (R (R (R Z5276 u42 42) u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5389 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R (R Z7734 u28 28) u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1895 u5 5) u38 38),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5755 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1127,(R u57 Z2095 57),Z3339⟩,⟨⟨Z548,(R (R Z6845 u28 28) u92 92),Z548,Z548⟩,Z1341,(R u46 Z2304 46),Z3780⟩,⟨⟨(R u7 Z722 7),Z7262,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1701 65),(R (R Z2585 u54 54) u58 58),(R (R Z4927 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5471 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u102 Z1957 102),(R u121 Z2955 121)⟩,⟨⟨(R u1 Z402 1),(R (R Z5772 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1174 71),Z2221,Z3443⟩,⟨⟨Z587,Z6892,Z587,Z587⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),Z2428,Z3858⟩,⟨⟨Z771,(R (R Z7450 u28 28) u92 92),Z771,Z771⟩,(R Z1787 u3 3),(R Z2661 u116 116),(R (R Z5019 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5612 u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z7799,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,(R u7 Z1996 7),(R u121 Z3048 121)⟩,⟨⟨Z467,(R (R Z5810 u63 63) u127 127),Z467,Z467⟩,Z1222,Z2241,Z3534⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6995 u28 28) u92 92),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1585,(R u46 Z2467 46),Z4777⟩,⟨⟨Z800,(R (R Z7610 u52 52) u116 116),Z800,Z800⟩,(R Z1816 u67 67),(R Z2770 u125 125),Z5238⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5666 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R Z7849 u52 52) u116 116),Z1076,Z1076⟩,(R u102 Z2057 102),(R u126 Z3203 126)⟩,⟨⟨Z520,Z6727,Z520,Z520⟩,(R u121 Z1271 121),Z2277,Z3619⟩,⟨⟨Z683,(R (R Z7108 u28 28) u92 92),Z683,Z683⟩,Z1652,(R u57 Z2515 57),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨(R u65 Z845 65),(R (R Z7671 u52 52) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1846,Z2831,(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5417 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z899,(R (R Z7738 u28 28) u92 92),Z899,Z899⟩,(R u102 Z1902 102),Z2913⟩,⟨⟨(R u71 Z365 71),(R (R Z5759 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1141 7),(R u121 Z2121 121),Z3353⟩,⟨⟨Z557,Z6858,Z557,Z557⟩,Z1378,Z2336,Z3801⟩,⟨⟨(R u71 Z736 71),(R (R Z7358 u28 28) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,(R (R Z2608 u116 116) u122 122),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5487 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R (R Z7758 u28 28) u92 92),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u102 Z1966 102),(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5778 u42 42) u63 63) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1197,Z2225,Z3471⟩,⟨⟨(R Z595 u92 92),Z6937,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u126 Z1541 126),Z2434,Z3862⟩,⟨⟨Z783,(R (R Z7488 u52 52) u116 116),Z783,Z783⟩,Z1793,Z2665,Z5025⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R (R (R Z5616 u42 42) u63 63) u106 106) u127 127),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u29 Z1032 29),(R (R Z7810 u52 52) u116 116),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u71 Z2013 71),(R Z3069 u127 127)⟩,⟨⟨Z478,(R (R Z5837 u63 63) u127 127),Z478,Z478⟩,(R u84 Z1226 84),Z2249,Z3564⟩,⟨⟨Z653,Z7018,Z653,Z653⟩,(R Z1604 u127 127),Z2487,(R (R Z4789 u42 42) u106 106)⟩,⟨⟨Z804,(R (R Z7632 u52 52) u116 116),Z804,Z804⟩,Z1820,(R u126 (R u102 Z2806 102) 126),(R (R Z5268 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5670 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1088,Z2064,(R u126 Z3302 126)⟩,⟨⟨Z526,(R (R Z6783 u28 28) u92 92),Z526,Z526⟩,Z1288,Z2287,Z3642⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1657 u92 92),(R u121 Z2538 121),(R (R Z4863 u42 42) u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R Z7688 u28 28) u92 92),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1853,Z2857,Z5343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5453 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R (R Z7742 u28 28) u92 92),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1909,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z369 71),(R (R Z5764 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),(R u121 Z2128 121),Z3375⟩,⟨⟨Z573,Z6865,Z573,Z573⟩,Z1386,(R (R Z2345 u110 110) u125 125),Z3823⟩,⟨⟨(R u71 Z745 71),(R (R Z7401 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1741,Z2613,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5505 u63 63) u127 127),Z87,Z87⟩,⟨(R Z969 u67 67),(R (R Z7763 u28 28) u92 92),(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R u102 Z1974 102) u110 110),(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5782 u42 42) u63 63) u106 106) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1210,Z2232,Z3498⟩,⟨⟨Z599,Z6973,Z599,Z599⟩,(R u126 Z1546 126),(R Z2450 u127 127),Z3875⟩,⟨⟨Z790,(R (R Z7520 u52 52) u116 116),Z790,Z790⟩,Z1799,(R (R Z2741 u54 54) u61 61),(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5637 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1053,Z7823,Z1053,Z1053⟩,(R u71 Z2021 71),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z489 u106 106),(R (R Z5852 u63 63) u127 127),(R Z489 u106 106),(R Z489 u106 106)⟩,Z1235,Z2259,Z3579⟩,⟨⟨(R u46 Z659 46),(R (R Z7032 u52 52) u116 116),(R u46 Z659 46),(R u46 Z659 46)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2501 u110 110),(R (R Z4828 u42 42) u106 106)⟩,⟨⟨Z808,(R (R Z7643 u28 28) u92 92),Z808,Z808⟩,Z1827,(R u126 Z2813 126),(R (R Z5272 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5686 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1103,(R u102 Z2070 102),(R u126 Z3306 126)⟩,⟨⟨Z538,(R (R Z6827 u52 52) u116 116),Z538,Z538⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2291 u106 106),Z3670⟩,⟨⟨(R Z704 u110 110),(R (R Z7192 u28 28) u92 92),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u1 Z1668 1),(R u121 Z2547 121),(R (R (R (R Z4867 u42 42) u63 63) u106 106) u127 127)⟩,⟨⟨Z864,(R (R Z7696 u28 28) u92 92),Z864,Z864⟩,(R Z1865 u116 116),(R Z2872 u127 127),(R (R Z5374 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5379 u42 42) u106 106),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z887 u20 20),(R (R Z7728 u52 52) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1870 u116 116),(R Z2877 u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z5706 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1124,Z2075,Z3327⟩,⟨⟨(R Z545 u67 67),(R (R Z6842 u28 28) u92 92),(R Z545 u67 67),(R Z545 u67 67)⟩,(R (R Z1338 u92 92) u122 122),(R u46 Z2299 46),Z3756⟩,⟨⟨(R u7 Z716 7),(R (R Z7253 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1695 65),Z2560,Z4894⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5468 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R (R Z7747 u28 28) u92 92),Z910,Z910⟩,(R u102 Z1953 102),(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5769 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2217,Z3422⟩,⟨⟨Z581,(R (R Z6879 u52 52) u116 116),Z581,Z581⟩,(R Z1392 u92 92),(R u62 (R u46 Z2364 46) 62),Z3833⟩,⟨⟨Z754,(R (R Z7446 u28 28) u92 92),Z754,Z754⟩,(R u102 Z1757 102),Z2655,(R (R Z5016 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5609 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z7780 u52 52) u116 116),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u7 Z1990 7),(R u57 Z3034 57)⟩,⟨⟨Z446,(R (R (R (R Z5787 u42 42) u63 63) u106 106) u127 127),Z446,Z446⟩,(R u84 Z1219 84),Z2238,Z3522⟩,⟨⟨Z632,(R (R Z6990 u52 52) u116 116),Z632,Z632⟩,(R u29 Z1556 29),Z2459,(R (R Z4774 u42 42) u106 106)⟩,⟨⟨Z797,Z7557,Z797,Z797⟩,(R Z1813 u67 67),(R Z2766 u125 125),Z5218⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5663 u42 42) u106 106),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R Z7842 u52 52) u116 116),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,Z2047,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z512,(R (R Z5871 u63 63) u127 127),Z512,Z512⟩,(R u57 (R u29 Z1248 29) 57),Z2274,Z3613⟩,⟨⟨Z679,(R (R Z7072 u28 28) u92 92),Z679,Z679⟩,Z1641,Z2507,Z4840⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1839 u52 52),Z2826,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5411 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R Z7735 u28 28) u92 92),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u102 Z1898 102),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z5756 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,(R u57 Z2097 57),Z3341⟩,⟨⟨Z551,(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),Z551,Z551⟩,(R Z1363 u28 28),Z2310,Z3783⟩,⟨⟨(R u7 Z723 7),Z7298,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1703 65),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4942 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5472 u42 42) u63 63) u106 106) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z7753 u28 28) u92 92),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u102 Z1960 102),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5773 u42 42) u63 63) u106 106) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2222,Z3446⟩,⟨⟨Z590,(R (R Z6907 u28 28) u92 92),Z590,Z590⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),Z2429,Z3859⟩,⟨⟨Z774,(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),Z774,Z774⟩,(R Z1788 u3 3),(R Z2662 u116 116),(R (R (R (R Z5020 u42 42) u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5613 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z7801 u52 52) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,(R u71 Z2007 71),(R u121 Z3058 121)⟩,⟨⟨Z469,(R (R Z5816 u63 63) u127 127),Z469,Z469⟩,Z1223,Z2242,Z3545⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z6997 u28 28) u92 92),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R Z1601 u93 93) u127 127),(R u46 Z2469 46),Z4779⟩,⟨⟨Z801,(R (R Z7616 u52 52) u116 116),Z801,Z801⟩,(R Z1817 u67 67),(R Z2771 u125 125),Z5243⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5667 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R (R Z7851 u52 52) u116 116),Z1077,Z1077⟩,(R u102 Z2058 102),(R u126 Z3208 126)⟩,⟨⟨Z522,(R (R Z6738 u28 28) u92 92),Z522,Z522⟩,(R u121 Z1276 121),Z2278,Z3620⟩,⟨⟨Z689,(R (R Z7128 u28 28) u92 92),Z689,Z689⟩,(R Z1653 u92 92),(R u57 Z2518 57),(R (R Z4860 u42 42) u106 106)⟩,⟨⟨(R u65 Z847 65),(R (R Z7680 u52 52) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1848,Z2852,(R (R Z5317 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5431,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u102 Z1903 102),Z2914⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5760 u42 42) u63 63) u106 106) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),(R u121 Z2123 121),Z3359⟩,⟨⟨Z559,Z6859,Z559,Z559⟩,Z1379,Z2339,Z3803⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1715,(R (R Z2610 u116 116) u122 122),(R (R Z4981 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5493 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R (R Z7759 u28 28) u92 92),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u102 Z1969 102),(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5779 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1203 u20 20),Z2226,Z3491⟩,⟨⟨(R Z596 u92 92),Z6955,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u126 Z1542 126),Z2438,Z3864⟩,⟨⟨Z785,Z7508,Z785,Z785⟩,Z1794,Z2719,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5619,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u29 Z1038 29),(R (R Z7813 u52 52) u116 116),(R u29 Z1038 29),(R u29 Z1038 29)⟩,(R u71 Z2016 71),Z3071⟩,⟨⟨Z480,Z5841,Z480,Z480⟩,(R u84 Z1227 84),Z2250,Z3566⟩,⟨⟨Z654,(R (R Z7020 u52 52) u116 116),Z654,Z654⟩,(R (R Z1605 u93 93) u127 127),Z2489,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z805,(R (R Z7633 u28 28) u92 92),Z805,Z805⟩,Z1822,(R u126 Z2807 126),(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R (R Z5671 u42 42) u63 63) u106 106) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1098 u30 30) u54 54),(R u102 Z2067 102),(R u126 Z3303 126)⟩,⟨⟨Z529,(R (R Z6796 u28 28) u92 92),Z529,Z529⟩,Z1296,Z2288,Z3649⟩,⟨⟨(R Z701 u110 110),(R (R Z7172 u52 52) u116 116),(R Z701 u110 110),(R Z701 u110 110)⟩,(R Z1658 u92 92),(R u121 Z2541 121),(R (R Z4864 u42 42) u106 106)⟩,⟨⟨(R u65 Z854 65),(R (R Z7690 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1857,Z2858,(R (R Z5351 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5464 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R (R Z7743 u28 28) u92 92),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1911,Z2928⟩,⟨⟨(R u71 Z370 71),(R (R Z5765 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),(R Z2131 u106 106),Z3376⟩,⟨⟨Z574,(R (R Z6867 u52 52) u116 116),Z574,Z574⟩,(R Z1388 u92 92),(R (R Z2346 u110 110) u125 125),Z3827⟩,⟨⟨(R u71 Z746 71),(R (R Z7424 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1744 102),Z2632,(R (R Z5012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5508 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z997 84),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R u102 Z1975 102) u110 110),(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5783 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1212,Z2233,Z3500⟩,⟨⟨(R u29 Z609 29),Z6978,(R u29 Z609 29),(R u29 Z609 29)⟩,(R Z1547 u93 93),(R Z2451 u127 127),Z3881⟩,⟨⟨Z791,(R (R Z7522 u28 28) u92 92),Z791,Z791⟩,Z1802,(R (R Z2744 u54 54) u61 61),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5642 u63 63) u127 127),Z290,Z290⟩,⟨Z1056,(R (R Z7825 u52 52) u116 116),Z1056,Z1056⟩,(R u71 Z2022 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R Z5859 u63 63) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u57 Z1239 57),Z2260,Z3589⟩,⟨⟨(R u46 Z661 46),(R (R Z7043 u28 28) u92 92),(R u46 Z661 46),(R u46 Z661 46)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2502 u110 110),Z4832⟩,⟨⟨Z809,(R (R Z7645 u28 28) u92 92),Z809,Z809⟩,Z1829,(R u126 (R u102 Z2815 102) 126),(R (R Z5273 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5692 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1113,(R u102 Z2071 102),(R Z3315 u127 127)⟩,⟨⟨(R Z540 u67 67),Z6835,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1322,(R Z2292 u106 106),Z3691⟩,⟨⟨Z705,(R (R Z7205 u28 28) u92 92),Z705,Z705⟩,(R u1 Z1672 1),(R u121 Z2548 121),Z4869⟩,⟨⟨Z873,Z7714,Z873,Z873⟩,Z1866,(R Z2873 u127 127),(R (R Z5375 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5380 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z890 u20 20),(R (R Z7732 u52 52) u116 116),(R Z890 u20 20),(R Z890 u20 20)⟩,Z1871,Z2878⟩,⟨⟨(R u7 Z343 7),(R (R Z5753 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,Z2076,Z3333⟩,⟨⟨Z546,(R (R Z6843 u28 28) u92 92),Z546,Z546⟩,(R Z1339 u122 122),(R u46 Z2300 46),Z3775⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1698 65),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5469 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R (R Z7749 u28 28) u92 92),Z915,Z915⟩,(R u102 Z1954 102),(R u57 Z2946 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z5770 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),Z2219,Z3425⟩,⟨⟨Z583,(R (R Z6883 u52 52) u116 116),Z583,Z583⟩,Z1393,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3835⟩,⟨⟨Z758,(R (R Z7448 u28 28) u92 92),Z758,Z758⟩,(R Z1762 u106 106),Z2658,(R (R Z5017 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5610 u42 42) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z7792 u52 52) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R u7 Z1992 7),(R u121 Z3046 121)⟩,⟨⟨Z452,(R (R (R (R Z5788 u42 42) u63 63) u106 106) u127 127),Z452,Z452⟩,(R u84 Z1220 84),Z2239,Z3527⟩,⟨⟨Z638,(R (R Z6992 u28 28) u92 92),Z638,Z638⟩,Z1559,Z2463,Z4775⟩,⟨⟨Z798,Z7561,Z798,Z798⟩,(R Z1814 u67 67),(R Z2767 u125 125),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5664 u42 42) u106 106),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R Z7844 u52 52) u116 116),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,(R Z2052 u38 38),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z514 u3 3),(R (R Z5872 u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u121 Z1265 121),Z2275,Z3614⟩,⟨⟨Z680,Z7073,Z680,Z680⟩,Z1642,(R u57 Z2509 57),Z4842⟩,⟨⟨(R u65 Z840 65),(R (R Z7651 u28 28) u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1844 u52 52),Z2828,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5414 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R (R Z7736 u28 28) u92 92),Z895,Z895⟩,(R u102 Z1899 102),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z5757 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1132 7),(R u57 Z2099 57),Z3351⟩,⟨⟨Z553,(R (R Z6847 u28 28) u92 92),Z553,Z553⟩,(R Z1364 u28 28),Z2332,Z3784⟩,⟨⟨(R u7 Z725 7),(R (R Z7353 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1704 65),Z2596,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5476,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z7755 u28 28) u92 92),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u102 Z1962 102),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5775 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,Z2223,Z3449⟩,⟨⟨(R Z593 u92 92),Z6923,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),Z2431,Z3860⟩,⟨⟨Z777,(R (R Z7452 u28 28) u92 92),Z777,Z777⟩,(R Z1791 u3 3),(R Z2663 u116 116),Z5021⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5614 u42 42) u106 106),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z7806 u52 52) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,(R u71 Z2010 71),(R u121 Z3059 121)⟩,⟨⟨Z472,Z5826,Z472,Z472⟩,Z1224,Z2247,Z3546⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1602 u93 93) u127 127),Z2485,Z4780⟩,⟨⟨Z802,(R (R Z7625 u52 52) u116 116),Z802,Z802⟩,Z1818,(R u126 Z2800 126),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5668 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1079,(R u102 Z2059 102),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z523,(R (R Z6754 u28 28) u92 92),Z523,Z523⟩,(R u121 Z1277 121),Z2285,Z3635⟩,⟨⟨Z690,(R (R Z7132 u28 28) u92 92),Z690,Z690⟩,(R Z1654 u92 92),(R u57 Z2524 57),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z7683 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1849,Z2854,(R (R Z5326 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5433 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R (R Z7740 u28 28) u92 92),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u102 Z1905 102),(R Z2925 u116 116)⟩,⟨⟨(R u71 Z367 71),(R (R Z5761 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),(R u121 Z2125 121),Z3372⟩,⟨⟨Z561,(R (R Z6861 u52 52) u116 116),Z561,Z561⟩,Z1384,(R (R Z2342 u110 110) u125 125),Z3805⟩,⟨⟨(R u71 Z740 71),(R (R Z7361 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1734 u38 38) u42 42),(R Z2611 u122 122),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5498 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R u102 Z1971 102) u110 110),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R Z5780 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1205 u20 20),Z2228,Z3493⟩,⟨⟨(R Z597 u92 92),(R (R Z6957 u52 52) u116 116),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u126 Z1544 126),Z2440,Z3866⟩,⟨⟨Z787,(R (R Z7510 u52 52) u116 116),Z787,Z787⟩,Z1796,Z2735,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z5620,Z287,Z287⟩,⟨(R Z1046 u5 5),(R (R Z7817 u52 52) u116 116),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u71 Z2018 71),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z483,(R (R Z5846 u63 63) u127 127),Z483,Z483⟩,Z1228,Z2251,Z3570⟩,⟨⟨(R u46 Z656 46),Z7027,(R u46 Z656 46),(R u46 Z656 46)⟩,Z1606,Z2497,(R (R Z4803 u42 42) u106 106)⟩,⟨⟨Z806,Z7639,Z806,Z806⟩,Z1823,(R u126 Z2809 126),(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨Z334,Z5673,Z334,Z334⟩,(R (R Z1100 u30 30) u54 54),(R u102 Z2068 102),(R u126 Z3304 126)⟩,⟨⟨Z531,Z6802,Z531,Z531⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2289 u106 106),Z3656⟩,⟨⟨(R Z702 u110 110),Z7179,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u1 Z1663 1),(R u121 Z2542 121),(R (R Z4865 u42 42) u106 106)⟩,⟨⟨(R u65 Z856 65),(R (R Z7693 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1859,Z2863,(R (R Z5353 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5465 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R (R Z7744 u28 28) u92 92),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1914,(R Z2929 u116 116)⟩,⟨⟨Z386,(R (R Z5766 u42 42) u106 106),Z386,Z386⟩,(R u71 Z1163 71),Z2189,Z3378⟩,⟨⟨Z576,(R (R Z6872 u52 52) u116 116),Z576,Z576⟩,(R Z1389 u92 92),(R Z2347 u125 125),Z3829⟩,⟨⟨(R u71 Z748 71),(R (R Z7434 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1750 102),(R Z2634 u52 52),(R (R Z5013 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5588 u42 42) u106 106),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u84 Z999 84),(R (R Z7765 u28 28) u92 92),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R u102 Z1976 102) u110 110),(R u57 Z3022 57)⟩,⟨⟨Z436,(R (R Z5784 u42 42) u106 106),Z436,Z436⟩,(R u84 Z1213 84),Z2235,Z3505⟩,⟨⟨(R Z621 u5 5),(R (R Z6980 u52 52) u116 116),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,(R Z2452 u127 127),(R (R Z4741 u42 42) u106 106)⟩,⟨⟨Z794,(R (R Z7527 u28 28) u92 92),Z794,Z794⟩,Z1803,Z2757,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5646 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1062,(R (R Z7828 u52 52) u116 116),Z1062,Z1062⟩,(R u71 Z2023 71),(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R Z491 u106 106),(R (R Z5861 u63 63) u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u57 (R u29 Z1242 29) 57),Z2261,Z3591⟩,⟨⟨Z663,(R (R Z7051 u52 52) u116 116),Z663,Z663⟩,Z1634,(R Z2503 u110 110),Z4833⟩,⟨⟨Z810,(R (R Z7647 u28 28) u92 92),Z810,Z810⟩,Z1831,(R u126 Z2816 126),(R (R Z5274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5697 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1114,(R u102 Z2072 102),Z3319⟩,⟨⟨(R Z541 u67 67),(R (R Z6839 u28 28) u92 92),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1331,Z2293,Z3696⟩,⟨⟨(R u7 Z707 7),(R (R Z7248 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1689 65),(R u121 Z2550 121),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z882,(R (R Z7716 u52 52) u116 116),Z882,Z882⟩,(R Z1867 u116 116),Z2874,(R (R Z5376 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21483 ok21483)
