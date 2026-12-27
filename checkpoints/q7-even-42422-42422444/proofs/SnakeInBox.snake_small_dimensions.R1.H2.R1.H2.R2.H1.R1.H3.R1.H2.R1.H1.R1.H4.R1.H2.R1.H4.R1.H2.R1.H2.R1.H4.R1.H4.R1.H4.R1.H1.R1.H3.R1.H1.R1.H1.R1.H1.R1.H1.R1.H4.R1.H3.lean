import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855827861528) (lf 8191210135125922136086) (lf 90117)) (node (lf 6778363941) (lf 112156629106712) (lf 6778363941) (lf 6778363941)) (node (lf 56630687899719) (lf 900819987475267638) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 6493929528659879837704) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 106507) (lf 837769595577647158) (lf 999887084515278880) (lf 106507)) (node (lf 1053944578863022218) (lf 8412535038512355262492) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174932173) (lf 954873077803057216) (lf 16174932173) (lf 16174932173)) (node (lf 1040505) (lf 8191120055436793167880) (lf 1040505) (lf 1040505))) (node (node (lf 12013756563) (lf 981894679258415176) (lf 999890383721447462) (lf 12013756563)) (node (lf 101716973740181) (lf 8043591158634331406380) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 954873078608461896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408169) (lf 6051225687487578062860) (lf 3408169) (lf 3408169))) (node (node (lf 120409073885339) (lf 963856087935844376) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 837768491032854580) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1117012562409160794) (lf 1859683) (lf 1859683)) (node (lf 3162463) (lf 693635711173345300) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1138823) (lf 819740903416971292) (lf 720660609754202138) (lf 1138823)) (node (lf 3691307043) (lf 1053959967663112216) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745161) (lf 9150611981338590085174) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735787) (lf 7010456377123196321800) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017453136196747268) (lf 954865384912748602) (lf 765702103586127908) (lf 81000834017453136196747268)) (node (lf 11611234445) (lf 1026906483658850332) (lf 11611234445) (lf 11611234445)) (node (lf 6107586579) (lf 1117004865827602496) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 828737105206640648) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 117656804655190) (lf 855785088968278072) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 9150422824656682041388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048106303450790821912) (lf 8486529204579442917448) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3522871) (lf 7010483400919983849484) (lf 3522871) (lf 3522871))) (node (node (lf 10805813403) (lf 1035922479140667416) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866551) (lf 7822320306140008218676) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603338648727339044) (lf 1144040757645852768) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539303) (lf 6494001592850987663380) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 8781415875692177211418) (lf 4630618117)) (node (lf 7046832167) (lf 1117018059967332376) (lf 7046832167) (lf 7046832167)) (node (lf 129207314784459) (lf 7822320309438543102010) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 8191075019440519381000) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 116553870213131) (lf 972867686445547556) (lf 1695889)) (node (lf 1450033) (lf 9150503880653881835548) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 1080981565829988416) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 999873890375745544) (lf 3244303) (lf 3244303))) (node (node (lf 963870385950048390) (lf 126453166162016) (lf 104460584534078) (lf 963870385950048390)) (node (lf 3825655861) (lf 9150485875051465343020) (lf 3825655861) (lf 3825655861)) (node (lf 1558295504352788506) (lf 9150621000632472748108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 7969759128750899150860) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 100059853537304) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9371900851529957670964) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 5903588682303826657288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539315) (lf 909808495569223700) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 900818890580885556) (lf 8191102054232423186464) (lf 319495)) (node (lf 10920940896786848202760) (lf 7379508363183486566428) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 13758931085) (lf 9150566947541339553850) (lf 13758931085) (lf 13758931085)) (node (lf 7986798647) (lf 6789149491433807593480) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 126453166161984) (lf 7453313359374526644262) (lf 11879456905)) (node (lf 12550840499) (lf 1035913683048071196) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1035953265466703936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 6272559594774731063308) (lf 3162395) (lf 3162395))) (node (node (lf 48929945329673) (lf 1080990363735162982) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297269) (lf 1026915279752134700) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418639) (lf 9150666041026793046100) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391829) (lf 5682272796012252938260) (lf 3391829) (lf 3391829))) (node (node (lf 10805805200) (lf 6442975256) (lf 10805805200) (lf 10805805200)) (node (lf 125907840344261) (lf 9150639001836842729524) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 6124985639985762959368) (lf 7047274569) (lf 7047274569)) (node (lf 98965106622488) (lf 6125057705276382412822) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 155659) (lf 9328918552) (lf 82470351978518) (lf 155659)) (node (lf 125906229436579) (lf 981901273039798296) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 8412634131997808754742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857655943338) (lf 675614715594063880) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1155211) (lf 981884783653765174) (lf 972865487422292000) (lf 1155211)) (node (lf 24741897609229) (lf 837755296893321244) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174915729) (lf 1026930672914726976) (lf 16174915729) (lf 16174915729)) (node (lf 991345) (lf 7231916385199915925512) (lf 991345) (lf 991345))) (node (node (lf 29139004497941) (lf 1080973871060746312) (lf 792726999885283370) (lf 29139004497941)) (node (lf 12416622757) (lf 9150395803058917769260) (lf 12416622757) (lf 12416622757)) (node (lf 66526426882073) (lf 8412679177889687191624) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 7010456379322219577356) (lf 3309867) (lf 3309867))) (node (node (lf 981886983818403978) (lf 1053928081825431576) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1532061) (lf 900818886352961588) (lf 1532061) (lf 1532061)) (node (lf 15504023779) (lf 8634112174264247173210) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 85771235622940) (lf 6789149501329412243482) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 119853210615832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 9372062982216054931510) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485287) (lf 8191047997842755108872) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7526974222789667537028) (lf 1026922978950807610) (lf 7453277329477995986980) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 1116978477548437532) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 116554675683392) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7969849198544423469064) (lf 3211529) (lf 3211529))) (node (node (lf 954862087519248516) (lf 1035945571099918422) (lf 882806689014251576) (lf 954862087519248516)) (node (lf 105015777091751) (lf 954857684640202796) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026697) (lf 9372062992111659581512) (lf 136903762026697) (lf 136903762026697)) (node (lf 3506491) (lf 720652913172807692) (lf 3506491) (lf 3506491))) (node (node (lf 88521223348365) (lf 98960341893144) (lf 88521223348365) (lf 88521223348365)) (node (lf 17047216310) (lf 8633977045384704884788) (lf 17047216310) (lf 17047216310)) (node (lf 125909316706469) (lf 1117024657037197408) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 765693307493105684) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 94567328645164) (lf 909811792090808346) (lf 10000343173)) (node (lf 3825606693) (lf 1117024657037197336) (lf 3825606693) (lf 3825606693)) (node (lf 8634058124478226456714) (lf 9371846811632964010042) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 6493992579054663139336) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 117653516058635) (lf 7010528451209908797478) (lf 1187857)) (node (lf 7583834161) (lf 8412670146501176623132) (lf 7583834161) (lf 7583834161)) (node (lf 119311307415701) (lf 1026940568519524416) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 8191264170624869285896) (lf 3195157) (lf 3195157))) (node (node (lf 31337759301653) (lf 136348502524000) (lf 972885278631592004) (lf 31337759301653)) (node (lf 35737953558553) (lf 9371864818334892130348) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 981901273442500692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 792710504929165324) (lf 3162443) (lf 3162443))) (node (node (lf 35736342749213) (lf 1116992771199516696) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 981883681256456244) (lf 1613893) (lf 1613893)) (node (lf 130857387704486) (lf 6493884492663606050824) (lf 130857387704486) (lf 130857387704486)) (node (lf 3473785) (lf 5903651740395191353366) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 7010555469509138186272) (lf 1368199)) (node (lf 58827831877675) (lf 8412526031313100505116) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1080966172667281466) (lf 6375989323) (lf 6375989323)) (node (lf 2040024) (lf 7453232278088559411208) (lf 2040024) (lf 2040024))) (node (node (lf 1450129) (lf 131950724382784) (lf 8781478932684030279718) (lf 1450129)) (node (lf 12282388643) (lf 1144000075715575836) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1144039658134208576) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293467) (lf 7231790286609372577804) (lf 3293467) (lf 3293467))) (node (node (lf 48932092846089) (lf 1080992562758418538) (lf 48932092846089) (lf 48932092846089)) (node (lf 16644513974) (lf 1144008871808598060) (lf 16644513974) (lf 16644513974)) (node (lf 105785658223678075989245982) (lf 1053959967663194198) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3539285) (lf 6493929535256949604372) (lf 3539285) (lf 3539285))) (node (node (lf 2886000675) (lf 131948912050200) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 8486340043499488362550) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032805) (lf 7010429355525432049672) (lf 8121032805) (lf 8121032805)) (node (lf 102263641554968) (lf 6494001593950499291158) (lf 102263641554968) (lf 102263641554968))))) (node (node (node (node (lf 548883) (lf 128651921014808) (lf 6125039693076896153626) (lf 548883)) (node (lf 125906229436549) (lf 1053958868151468056) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 9150539923744552026166) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574823) (lf 675614717875765256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 747687702794911780) (lf 1155085)) (node (lf 1351106279510458380) (lf 9150422815860589019164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 131955221430416) (lf 1117002666804314176) (lf 131955221430416) (lf 131955221430416)) (node (lf 925761) (lf 8191147077034557440008) (lf 925761) (lf 925761))) (node (node (lf 83417800140907063963435012) (lf 963886877550231636) (lf 7969822198936891752496) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 7379517379178834346028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865737) (lf 9150566955237920948296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375413) (lf 7969687071156861091852) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 810742494416699416) (lf 18143888236565) (lf 18143888236565)) (node (lf 102266662387868) (lf 981883680853590068) (lf 102266662387868) (lf 102266662387868)) (node (lf 15772475619) (lf 1035953265466703968) (lf 15772475619) (lf 15772475619)) (node (lf 3424613) (lf 7010483405318030360596) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 963856091493089308) (lf 8191102050933888303130) (lf 1597587)) (node (lf 1035927981061849222) (lf 125351037239320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 981886979388473402) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374734) (lf 6272613635771236352008) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 139275) (lf 1116994971498381370) (lf 828752498369429540) (lf 139275)) (node (lf 4228259887) (lf 900805693824106524) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1080980466318344256) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 882780298453483528) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 1117010364661170262) (lf 1071957873766481976) (lf 47832447000599)) (node (lf 105015642742935) (lf 1026915279751872556) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006221000) (lf 963882476886474828) (lf 136354006221000) (lf 136354006221000)) (node (lf 3309887) (lf 738667311682322444) (lf 3309887) (lf 3309887))) (node (node (lf 720662262378037388) (lf 98962489376792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592289) (lf 7896161325630509187124) (lf 4362592289) (lf 4362592289)) (node (lf 125909249589412) (lf 9150621013826612281444) (lf 125909249589412) (lf 125909249589412)) (node (lf 3285391) (lf 828743702276407316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 1035922481624170540) (lf 6493992592248802672672) (lf 11074117765)) (node (lf 7046897701) (lf 7527046286976412385308) (lf 7046897701) (lf 7046897701)) (node (lf 42336231399437) (lf 8043735281518988918842) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 738665110377365512) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 6442975239) (lf 7010555472807673069606) (lf 2214731785)) (node (lf 131953275011216) (lf 9150539909450900865052) (lf 131953275011216) (lf 131953275011216)) (node (lf 117112082825364) (lf 1117012562409111616) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227927) (lf 8781623031379431981064) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 139646433230859) (lf 999917870841004102) (lf 48930482233367)) (node (lf 66524279136281) (lf 8043744281021662281772) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410617757850) (lf 1053958868151566420) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293515) (lf 7453313345080875483148) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293661) (lf 963872580610506776) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1053941275965521972) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7453115184498247565320) (lf 62129454243941) (lf 62129454243941)) (node (lf 3416479) (lf 6051252714582900473878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899151881) (lf 1035926879402246196) (lf 828750299346173984) (lf 4899151881)) (node (lf 90068884478223274941366282) (lf 9150395794262824747036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 8523735103) (lf 8781397851398063046664) (lf 8523735103) (lf 8523735103))) (node (node (lf 1812127763) (lf 139647037456448) (lf 855775195645329446) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 9371972895929856196636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122060287959190) (lf 1144040757645852736) (lf 122060287959190) (lf 122060287959190)) (node (lf 3473693) (lf 8191020978444014092300) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 1144050654123114616) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 9150620983040286703660) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699579599) (lf 8634103164865969160278) (lf 140202699579599) (lf 140202699579599)) (node (lf 3490135) (lf 8191029990041315360788) (lf 3490135) (lf 3490135))) (node (node (lf 15235063971) (lf 963880277192015896) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 954863182198341686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032777) (lf 7969660047360073564168) (lf 8121032777) (lf 8121032777)) (node (lf 9328656408) (lf 8191102048734865047574) (lf 9328656408) (lf 9328656408))))) (node (node (node (node (lf 1138821) (lf 136348770959384) (lf 7010483408616565243930) (lf 1138821)) (node (lf 1026919682161262724) (lf 981902372551442456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 1035927976699232310) (lf 57729259986953) (lf 57729259986953)) (node (lf 110621361578709332567638062) (lf 6125012661583527231496) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 42334217805837) (lf 102258876825611) (lf 8781397866791225835556) (lf 42334217805837)) (node (lf 11879686315) (lf 954848888547180572) (lf 11879686315) (lf 11879686315)) (node (lf 5839167571) (lf 112156629106752) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 828737102924939272) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 972874282441424944) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 9371765739143089799212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 1053952271081799752) (lf 53332287234073) (lf 53332287234073)) (node (lf 3506485) (lf 6125039685380314759180) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635348) (lf 954857684640038936) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956087) (lf 1053941275965259828) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 1144039658134208608) (lf 15772442787) (lf 15772442787)) (node (lf 3359079) (lf 720657311219318804) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 7010528444612839030810) (lf 1409359877)) (node (lf 2617548809) (lf 136347495694360) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 1053944574500143162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913457) (lf 7231844327605877866504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647179) (lf 109960491499584) (lf 882795693897973796) (lf 647179)) (node (lf 7449468971) (lf 9150485866255372320796) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 117654187327552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 882780300735184904) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 8781623057767711047736) (lf 84023517546408279781031942)) (node (lf 855785096552431766) (lf 1116987273641459756) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 50033349713947) (lf 1117004865827766348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342661) (lf 747674510937079820) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 1080962874132037656) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8486457135990288580660) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 9150666050922397696102) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391859) (lf 8191237155624174780436) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 837768496066019380) (lf 738678306798600224) (lf 13221798021)) (node (lf 7046832137) (lf 8633850931400998748188) (lf 7046832137) (lf 7046832137)) (node (lf 182524098150412) (lf 9371900854828492554298) (lf 182524098150412) (lf 182524098150412)) (node (lf 8121147447) (lf 738665112659066888) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 125353386082368) (lf 792724800862027814) (lf 10805715085)) (node (lf 3691421747) (lf 9150548916650155622428) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 128649974775872) (lf 52232775720983) (lf 52232775720983)) (node (lf 3408153) (lf 5682263784414951669772) (lf 3408153) (lf 3408153))) (node (node (lf 18143619751945) (lf 1080989264223535204) (lf 999917871512141912) (lf 18143619751945)) (node (lf 8120639541) (lf 9371909854331165917228) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 8634103163766457532500) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440973) (lf 76972793839628) (lf 3440973) (lf 3440973))) (node (node (lf 87046200935750735069642768) (lf 109955995140120) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 8634103146174271488052) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243913) (lf 5534689829625983565832) (lf 62129454243913) (lf 62129454243913)) (node (lf 85770966892568) (lf 7010483406417541988374) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 900799099506311300) (lf 1116991672695062580) (lf 882793492593016864) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 7379517370382741323804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972619) (lf 9150639005135377612858) (lf 14966972619) (lf 14966972619)) (node (lf 17114710238) (lf 7231889363602151653384) (lf 17114710238) (lf 17114710238))) (node (node (lf 14161191059) (lf 954873081494143048) (lf 972868784883286054) (lf 14161191059)) (node (lf 11363446580124630417428) (lf 9371999917527620468764) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106603593) (lf 1117024657037197376) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244321) (lf 5903633720499123699724) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897477251082) (lf 837755296490422296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325083) (lf 819754092523339828) (lf 12819325083) (lf 12819325083)) (node (lf 139652943757518) (lf 1026940568519573594) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440987) (lf 6272586620770541846548) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 1035937872303685656) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1035927976698970166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 5903633718300100444168) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 116557292929048) (lf 792716004769005590) (lf 116557292929048) (lf 116557292929048)))))) (node (node (node (node (node (lf 155653) (lf 6442647559) (lf 855766399552307222) (lf 155653)) (node (lf 6778429477) (lf 1080976068271767576) (lf 6778429477) (lf 6778429477)) (node (lf 98530627489893313900199942) (lf 8412616117599299239990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 6789077433839769534472) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 100064618348598) (lf 87967910117408) (lf 221195)) (node (lf 1417261) (lf 8633895967397272535068) (lf 1417261) (lf 1417261)) (node (lf 16174932169) (lf 963880277192015936) (lf 16174932169) (lf 16174932169)) (node (lf 1040497) (lf 765686710423339016) (lf 1040497) (lf 1040497))) (node (node (lf 14161240211) (lf 109960223260744) (lf 1071947978162110502) (lf 14161240211)) (node (lf 12148170917) (lf 810742497369554988) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348761) (lf 9150539933640156676168) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 85768349646872) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 837768493180338228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 1144034160576036954) (lf 6913040483) (lf 6913040483)) (node (lf 3211615) (lf 7969687075554907602964) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204359) (lf 837755301926486044) (lf 6493992588950267789338) (lf 1204359)) (node (lf 3691372583) (lf 1080981565829988376) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098123534404) (lf 9371972910223507357750) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132507192090831) (lf 693629114103578632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112710479126669) (lf 981886982677020730) (lf 6789194542823244169252) (lf 112710479126669)) (node (lf 11879686309) (lf 1035913683047809052) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 1144026463994478656) (lf 14430150867) (lf 14430150867)) (node (lf 3547567) (lf 7231979435594699227144) (lf 3547567) (lf 3547567))) (node (node (lf 954862087519248530) (lf 117657073090646) (lf 7969849224932702535736) (lf 954862087519248530)) (node (lf 105015777091763) (lf 9371783753541599313964) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441764553) (lf 9150611991234194735176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3359035) (lf 7231844329804901122060) (lf 3359035) (lf 3359035))) (node (node (lf 86322065875085) (lf 1080958476085461016) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819316918) (lf 900818887963639860) (lf 12819316918) (lf 12819316918)) (node (lf 13134550210374361710628) (lf 1080992560946430048) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359083) (lf 6789149498030877360148) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 792718203792261146) (lf 2483200005)) (node (lf 3825524745) (lf 1053968763756265496) (lf 3825524745) (lf 3825524745)) (node (lf 129207314768067) (lf 7896107285733515526202) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 720650714149552136) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 116557561364544) (lf 999889284209819684) (lf 1695883)) (node (lf 4362477613) (lf 9371864809538799108124) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530437) (lf 1117010363385823296) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 74773770584072) (lf 3260687) (lf 3260687))) (node (node (lf 117659959222406) (lf 128652189450336) (lf 999903577860980798) (lf 117659959222406)) (node (lf 31339772813337) (lf 7822338316140471222316) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245066955) (lf 9150639015030982262860) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293511) (lf 765688909446594572) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 900819985864507416) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 963869282746941492) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 6051162634893771505672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3252619) (lf 972858890352525332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 900818890849321012) (lf 747685506053357600) (lf 581639)) (node (lf 10920940896786848186376) (lf 7822230220953321111580) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 112713499443340) (lf 1026922976333529146) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986667575) (lf 7010510420318724866056) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 128652189450304) (lf 7969822193439333613606) (lf 1187977)) (node (lf 12148170915) (lf 1053928081825988636) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1053967664244621376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195163) (lf 6493920523659648335884) (lf 3195163) (lf 3195163))) (node (node (lf 48932092846101) (lf 1117019160485757030) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416630964) (lf 1053936877919010860) (lf 12416630964) (lf 12416630964)) (node (lf 105784551419033653416149022) (lf 981902372954128470) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424597) (lf 5903633724897170210836) (lf 3424597) (lf 3424597))) (node (node (lf 1319056) (lf 125351036977176) (lf 1319056) (lf 1319056)) (node (lf 125908377215173) (lf 7379535399074901999670) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454227529) (lf 6272559592575707807752) (lf 62129454227529) (lf 62129454227529)) (node (lf 98965375057944) (lf 6493992586751244533782) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 286731) (lf 125353386082328) (lf 972859989864153110) (lf 286731)) (node (lf 99517413499013) (lf 116554675683352) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 9150503894947532996662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 7453160220494521352200) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1269899) (lf 100064618610742) (lf 999887085186564128) (lf 1269899)) (node (lf 26941055082509) (lf 7379535384781250838556) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174882961) (lf 1035937872303685696) (lf 16174882961) (lf 16174882961)) (node (lf 991329) (lf 792708305905909768) (lf 991329) (lf 991329))) (node (node (lf 46731190542357) (lf 1117002668079775816) (lf 828755796904312874) (lf 46731190542357)) (node (lf 12416622741) (lf 9371756731943835041836) (lf 12416622741) (lf 12416622741)) (node (lf 53332287332425) (lf 9150548940839411433544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 7231817308207136849932) (lf 3457325) (lf 3457325))) (node (node (lf 8043618171440365453450) (lf 1080949679992307736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1482925) (lf 918833285130879028) (lf 1482925) (lf 1482925)) (node (lf 15772459235) (lf 9150621008329054142554) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 6272613642368306118676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 900805696709787676) (lf 7010510430214329516058) (lf 1335435)) (node (lf 127005875298467) (lf 1080983764853276696) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 900822184887844922) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411994831) (lf 693629116385280008) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046280383705464964) (lf 1035930178205564986) (lf 7969786163542802956324) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1144000075715313692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 1026937269984591936) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 8191210127429340741640) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1035945571368353878) (lf 909828284765225016) (lf 1237015)) (node (lf 105015777091735) (lf 963864884029161516) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117012018962530504) (lf 954875277631717452) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522875) (lf 6493992581253686394892) (lf 3522875) (lf 3522875))) (node (node (lf 10805813397) (lf 900818886352863256) (lf 10805813397) (lf 10805813397)) (node (lf 35738356228145) (lf 9150485879449511854132) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369781444) (lf 1144046255204073568) (lf 15369781444) (lf 15369781444)) (node (lf 3506539) (lf 7010555462912068419604) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074084997) (lf 94567060471852) (lf 909811794104107034) (lf 11074084997)) (node (lf 3288637449) (lf 6641602571436743295004) (lf 3288637449) (lf 3288637449)) (node (lf 8634058123378647646346) (lf 918836585008037946) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1666396739890462770) (lf 6789140484234552836104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 117657073008704) (lf 7453250308979743342630) (lf 1140957193)) (node (lf 132503030833297) (lf 8486457122796149047324) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551708356) (lf 1035947767908483136) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227925) (lf 909801898499457032) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 136347495694347) (lf 999906876395864132) (lf 48929945346069)) (node (lf 66524816023607) (lf 954857685445673004) (lf 66524816023607) (lf 66524816023607)) (node (lf 122060489244874) (lf 9150566961834990714964) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195211) (lf 7453277316283856453644) (lf 3195211) (lf 3195211))) (node (node (lf 35736342732825) (lf 1144014369366392856) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 8486484157588052852788) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503999142) (lf 6789032397843495747592) (lf 15503999142) (lf 15503999142)) (node (lf 3539321) (lf 6125012669280108625942) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 98965106982964) (lf 792721502327144480) (lf 1122313)) (node (lf 58827831894059) (lf 8486313007608072929308) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1116994970223116346) (lf 7449731147) (lf 7449731147)) (node (lf 2039992) (lf 7969741112153366380552) (lf 2039992) (lf 2039992))) (node (node (lf 1204243) (lf 136348502523968) (lf 855775193363628070) (lf 1204243)) (node (lf 12282388627) (lf 8486529180390187106332) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1053968763756265536) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326235) (lf 666609715362562060) (lf 3326235) (lf 3326235))) (node (node (lf 84628054252200188107210772) (lf 1117021359777448042) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16644513972) (lf 8486529189186280128556) (lf 16644513972) (lf 16644513972)) (node (lf 122610245099727) (lf 1080981565830070358) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359063) (lf 6789077440436839301140) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 136347495432216) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9150422830154240180278) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 7231790284410349322248) (lf 7047258185) (lf 7047258185)) (node (lf 102263909990424) (lf 6789149499130388987926) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 548899) (lf 128649974185995) (lf 6272613645666841002010) (lf 548899)) (node (lf 810742502000967812) (lf 1080980466318344216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 963870382258569270) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 8781325793804024987656) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 24740957921293) (lf 1080963975456096310) (lf 7969741127546529169444) (lf 24740957921293)) (node (lf 1351104630041640972) (lf 9371783744745506291740) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131955221397648) (lf 1144024264971190336) (lf 131955221397648) (lf 131955221397648)) (node (lf 794689) (lf 792708308187611144) (lf 794689) (lf 794689))) (node (node (lf 83418980732527781374738436) (lf 963886877818667092) (lf 828759095439196208) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 9371927884122838220872) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391797) (lf 693631315408535564) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 819749693805658136) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 98962489475124) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1053967664244621408) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 7231844334202947633172) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 85770967449628) (lf 747682207518474266) (lf 1597603)) (node (lf 126456052375686) (lf 126450683084824) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979623499) (lf 102261024358458) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788341966) (lf 6493974564656153624584) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 385041) (lf 1144016569262653498) (lf 7231979450987862016036) (lf 385041)) (node (lf 7449485359) (lf 8412616103305648078876) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1117009263874179136) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7453367386077380771848) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 1144031962157006934) (lf 909828286778523704) (lf 84022336846697872777953286)) (node (lf 855785096552530086) (lf 1035922479140831276) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136354006204616) (lf 9150566957436944203852) (lf 136354006204616) (lf 136354006204616)) (node (lf 3350935) (lf 6494001588452941152268) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 1026919677798285336) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 8043735278220454035508) (lf 4362477601) (lf 4362477601)) (node (lf 15369535652) (lf 9150639028225121796196) (lf 15369535652) (lf 15369535652)) (node (lf 3309935) (lf 7231979442191768993812) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 1080958477897957420) (lf 6789140497428692369440) (lf 13221601413)) (node (lf 7046733833) (lf 7822194192156302082076) (lf 7046733833) (lf 7046733833)) (node (lf 182524098199620) (lf 954865382027067450) (lf 182524098199620) (lf 182524098199620)) (node (lf 15168323762) (lf 7453223270889304653832) (lf 15168323762) (lf 15168323762))) (node (node (lf 3288473609) (lf 9060483136) (lf 792724798580326438) (lf 3288473609)) (node (lf 131953275011216) (lf 9371900838335818137628) (lf 131953275011216) (lf 131953275011216)) (node (lf 118761551593620) (lf 1144034160575987776) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277079) (lf 999873891047030792) (lf 3277079) (lf 3277079))) (node (node (lf 31337759301641) (lf 1035953267681312868) (lf 118754235842630) (lf 31337759301641)) (node (lf 4362543157) (lf 963864884700430380) (lf 4362543157) (lf 4362543157)) (node (lf 999919527894007962) (lf 1080980466318442580) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342667) (lf 7969822179145682452492) (lf 3342667) (lf 3342667))) (node (node (lf 53328528744465) (lf 102261024309272) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926090784102505085681668) (lf 1080962874132398132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 7969624018563054534664) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 6125039690877872898070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760533807327459983364) (lf 1035926879670681652) (lf 8191210140623480274976) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 9371756723147742019612) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695947) (lf 9371972912422530613306) (lf 1695947) (lf 1695947)) (node (lf 8523604031) (lf 6494019600652427411464) (lf 8523604031) (lf 8523604031))) (node (node (lf 10134659219) (lf 139646432968715) (lf 882796791127900198) (lf 10134659219)) (node (lf 1482805) (lf 8634112140179386712092) (lf 1482805) (lf 1482805)) (node (lf 122060220809366) (lf 1080992560946430016) (lf 122060220809366) (lf 122060220809366)) (node (lf 3490077) (lf 666609717644263436) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 774704900767711256) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 9150638997438796218412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610177982670) (lf 9150611998930776129622) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178841) (lf 675621314945531924) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 981894675969933336) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 963870381587300406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 8191020976244990836744) (lf 1925227) (lf 1925227)) (node (lf 109960223064088) (lf 747680008495218710) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1204357) (lf 139647037456408) (lf 7231844337501482516506) (lf 1204357)) (node (lf 8412526040113556504708) (lf 117654187327512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1053942375477149750) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361578709332299202606) (lf 6272586614173472079880) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80999653353768227677749252) (lf 102263910039610) (lf 6494019616045590200356) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 963856087936139292) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1026932871938015296) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 7453313342881852227592) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 1117009265149542484) (lf 96764003139632) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 837764092986343468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769369) (lf 1080973869248675912) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522869) (lf 6272613637970259607564) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635340) (lf 963864884028997656) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705591) (lf 1080962874132135988) (lf 69823216705591) (lf 69823216705591)) (node (lf 8634112179769926238370) (lf 1053968763756265568) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408231) (lf 7010501419716539875348) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 1035913685262712860) (lf 765696603746287642) (lf 4630585349)) (node (lf 7046750245) (lf 139646433230872) (lf 7046750245) (lf 7046750245)) (node (lf 120410416455883) (lf 1080966172667019322) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194289) (lf 720650711867850760) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590002182) (lf 112155286831115) (lf 972867685371658276) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9371846795140289593372) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1026938369496236096) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326221) (lf 8781532959386884407304) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145171) (lf 125353386082400) (lf 1071957873766760504) (lf 118209782145171)) (node (lf 855784546461073558) (lf 1144008871808335916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275530) (lf 1144026463994642508) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 6789167508031340363788) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 1116991671687872536) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 8634031088580233429044) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424627) (lf 882786897804951572) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 98965106720820) (lf 6494001599448057430048) (lf 1105927)) (node (lf 7046897673) (lf 9150359765465805717532) (lf 7046897673) (lf 7046897673)) (node (lf 13758980293) (lf 963872581281824826) (lf 13758980293) (lf 13758980293)) (node (lf 8523800663) (lf 8781388844198808289288) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 125353654517824) (lf 7010591501604692099110) (lf 11879456909)) (node (lf 3959857203) (lf 981870487116922908) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 131948912312384) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424537) (lf 5903624713299868942348) (lf 3424537) (lf 3424537))) (node (node (lf 31338296188949) (lf 1117018061242564708) (lf 1071975465952804952) (lf 31338296188949)) (node (lf 4362543129) (lf 8486484153190006341676) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 9150611997831264501844) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457357) (lf 8191264172823892541452) (lf 3457357) (lf 3457357))) (node (node (lf 10805805200) (lf 116553870213144) (lf 10805805200) (lf 10805805200)) (node (lf 125907840311491) (lf 8855464075059188760628) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161895) (lf 5682263782215928414216) (lf 7584161895) (lf 7584161895)) (node (lf 85771235328024) (lf 7969714098252183502870) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 109960357789828) (lf 1116991672963498036) (lf 882793494874718240) (lf 109960357789828)) (node (lf 1053936882281627786) (lf 7527091322972686172188) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714443) (lf 9150666026733141884986) (lf 16040714443) (lf 16040714443)) (node (lf 17114710206) (lf 765686708141637640) (lf 17114710206) (lf 17114710206))) (node (node (lf 10403111059) (lf 963880280480464968) (lf 91266445000742) (lf 10403111059)) (node (lf 1387137825643986964) (lf 9150666010240467468316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 1144046255204073536) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 6272568601973985820684) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 85766202163224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824107) (lf 7379517383576880857140) (lf 12550824107) (lf 12550824107)) (node (lf 1144036915530088654) (lf 1035947767908532314) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3473755) (lf 6789095454835348815892) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 1117002666804314136) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 1053942375476887606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630361895557480490) (lf 6051207670890045292552) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 116557561364504) (lf 7010591492808599076886) (lf 116557561364504) (lf 116557561364504)))))) (node (node (node (node (node (lf 286725) (lf 9060483096) (lf 882787997316579350) (lf 286725)) (node (lf 55528894341157) (lf 1117004865827602456) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 9371846809433940754486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 7010438362724686807048) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 352267) (lf 900819990360948790) (lf 7969903254934091546656) (lf 352267)) (node (lf 26941055131685) (lf 9150404801462079504412) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915785) (lf 981894675969933376) (lf 16174915785) (lf 16174915785)) (node (lf 1040481) (lf 6789194527430081380360) (lf 1040481) (lf 1040481))) (node (node (lf 7748434236364146507923) (lf 109960491696200) (lf 792726997603581994) (lf 7748434236364146507923)) (node (lf 12148170901) (lf 8633886968994110799916) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882121) (lf 8043744296414825070664) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522857) (lf 6272586616372495335436) (lf 3522857) (lf 3522857))) (node (node (lf 837755303000948874) (lf 1026906483658555416) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1532085) (lf 8855274923874838855732) (lf 1532085) (lf 1532085)) (node (lf 7181475939) (lf 8634103167064992415834) (lf 7181475939) (lf 7181475939)) (node (lf 3244383) (lf 693635713455046676) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335431) (lf 85770967187484) (lf 738675008263716890) (lf 1335431)) (node (lf 6912663591) (lf 1117010363385823256) (lf 6912663591) (lf 6912663591)) (node (lf 12101532535098123517960) (lf 9371981917422762115126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140203907735783) (lf 7453178234893030866952) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552868493) (lf 102263641866298) (lf 7010555471708161441828) (lf 112711552868493)) (node (lf 97318390243469) (lf 1053928081825726492) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 963886874261880896) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 855758700689211400) (lf 3383707) (lf 3383707))) (node (node (lf 954862087049461892) (lf 1026938371845161046) (lf 855785091249979448) (lf 954862087049461892)) (node (lf 101717107957927) (lf 900814488306450476) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 9150620998433449492552) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391803) (lf 720652910891106316) (lf 3391803) (lf 3391803))) (node (node (lf 10537361557) (lf 1116987273641295896) (lf 10537361557) (lf 10537361557)) (node (lf 139650796044470) (lf 8412616116499787612212) (lf 139650796044470) (lf 139650796044470)) (node (lf 1603336999258325028) (lf 1117021358502264928) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 7010510426915794632724) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 94567060209708) (lf 828747000811290650) (lf 4630683653)) (node (lf 7046897703) (lf 1117019159478976536) (lf 7046897703) (lf 7046897703)) (node (lf 8043708269824413548682) (lf 900822186498523194) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 6125057697579801018376) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 117653516058631) (lf 1071946878650482724) (lf 1695879)) (node (lf 7583703085) (lf 8043735265026314502172) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530389) (lf 1144031961552699456) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 1071931485487415304) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 131950455947360) (lf 972885277557702724) (lf 18143619768341)) (node (lf 66524279136309) (lf 918828888426643500) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 963886874932985940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342663) (lf 8781415867995595816972) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 918834384642424856) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8486466143189543338036) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 6124949611188743929864) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408249) (lf 999880488116797460) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 954862086109429812) (lf 7969759139746015428640) (lf 1122439)) (node (lf 1400875) (lf 8043591149838238384156) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1035930175722487866) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 131950455947328) (lf 8191183122324250886182) (lf 11879587985)) (node (lf 12148170899) (lf 1080949679992864796) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1080989262411497536) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244315) (lf 6789068428839538032652) (lf 3244315) (lf 3244315))) (node (node (lf 31338296188937) (lf 1117019160754192486) (lf 31338296188937) (lf 31338296188937)) (node (lf 136351858475188) (lf 1080958476085887020) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658228184424664121374) (lf 1026938369496318038) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473749) (lf 6051207677487115059220) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 126450682822680) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 837769592691966006) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161893) (lf 6493920521460625080328) (lf 7584161893) (lf 7584161893)) (node (lf 100064618266648) (lf 7231862349700968775702) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548875) (lf 126452897726488) (lf 999881587628425238) (lf 548875)) (node (lf 125906229502117) (lf 1026937269984591896) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 954863183003811894) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7969669054559328321544) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 100064887046198) (lf 6494001601647080685604) (lf 1400971)) (node (lf 11068262641749675245580) (lf 837755299040804892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131955221430472) (lf 1053952271081603136) (lf 131955221430472) (lf 131955221430472)) (node (lf 991297) (lf 7453277314084833198088) (lf 991297) (lf 991297))) (node (node (lf 46732801155093) (lf 1144024265575612488) (lf 93465468256298) (lf 46732801155093)) (node (lf 101716973625493) (lf 6863008545114027376684) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 9371909869724328706120) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506477) (lf 693631313126834188) (lf 3506477) (lf 3506477))) (node (node (lf 981886983751221386) (lf 1116978477548142616) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1482909) (lf 954862082686713908) (lf 1482909) (lf 1482909)) (node (lf 15369789635) (lf 9150639022727563657306) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 6493974571253223391252) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 954848891969896476) (lf 747682205236772890) (lf 1597579)) (node (lf 100066766635142) (lf 1117012562409111576) (lf 100066766635142) (lf 100066766635142)) (node (lf 14564270217) (lf 954865381221597242) (lf 14564270217) (lf 14564270217)) (node (lf 140203773485263) (lf 6051252706886319079432) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046286980976582794) (lf 1053944576715079738) (lf 8191147092427720228900) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 7822320292945868685340) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1035944469373550656) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 855758702970912776) (lf 3260681) (lf 3260681))) (node (node (lf 30238247673875) (lf 1080981567642140758) (lf 972878680487936056) (lf 30238247673875)) (node (lf 101717107859607) (lf 981879282807078956) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374647496) (lf 8634031101774372962380) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211583) (lf 738667309400621068) (lf 3211583) (lf 3211583))) (node (node (lf 10805813389) (lf 963869282075574296) (lf 10805813389) (lf 10805813389)) (node (lf 35738356228129) (lf 918833286473154612) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369781412) (lf 1144050653250650208) (lf 15369781412) (lf 15369781412)) (node (lf 3244399) (lf 792714905257377812) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221568645) (lf 94564442800139) (lf 972862188887408666) (lf 13221568645)) (node (lf 7046832165) (lf 774704902110019612) (lf 7046832165) (lf 7046832165)) (node (lf 8634058124478159274122) (lf 9150503897146556252218) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 7010501413119470108680) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 119852807749643) (lf 8191120071929467584550) (lf 2214731789)) (node (lf 11879678096) (lf 8634031075386093895708) (lf 11879678096) (lf 11879678096)) (node (lf 118761551708308) (lf 1053962166686400576) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162391) (lf 8191327221019652587528) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 136348770959456) (lf 1071964470836527172) (lf 18143619768329)) (node (lf 3825655833) (lf 8634031084182186917932) (lf 3825655833) (lf 3825655833)) (node (lf 122060489244826) (lf 1026937269984690260) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244363) (lf 7969786150348663422988) (lf 3244363) (lf 3244363))) (node (node (lf 53328528777241) (lf 102258876825624) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 1026919677798645812) (lf 55530505183301) (lf 55530505183301)) (node (lf 15973802150) (lf 7010393326728413020168) (lf 15973802150) (lf 15973802150)) (node (lf 3187075) (lf 7010456384819777716246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899020805) (lf 98965375418420) (lf 7010591498306157215776) (lf 4899020805)) (node (lf 58827831861283) (lf 8633886960198017777692) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1144016568389992506) (lf 6375989319) (lf 6375989319)) (node (lf 16711876792) (lf 8191102041038283653128) (lf 16711876792) (lf 16711876792))) (node (node (lf 1543675923) (lf 136347495432203) (lf 7453340380972290916390) (lf 1543675923)) (node (lf 12550824099) (lf 8634103132980131954716) (lf 12550824099) (lf 12550824099)) (node (lf 122060287959250) (lf 1080990361923141696) (lf 122060287959250) (lf 122060287959250)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252200188107210760) (lf 1117024658312331376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 8855464070661142249516) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1117010363385905238) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408215) (lf 675621312663830548) (lf 3408215) (lf 3408215))) (node (node (lf 11476967587) (lf 139646432968728) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 900819985864589366) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121098345) (lf 666607516339306504) (lf 8121098345) (lf 8121098345)) (node (lf 9060220952) (lf 7010510428015306260502) (lf 9060220952) (lf 9060220952))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950724382744) (lf 6493974574551758274586) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 1117009263874179096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745223) (lf 9371909859828724056118) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833839) (lf 5903651732698609958920) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 42333143965709) (lf 1116992772475125814) (lf 8191102056431446442020) (lf 42333143965709)) (node (lf 1351106279510409228) (lf 900805692213428252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 131955087179920) (lf 954875276826345536) (lf 131955087179920) (lf 131955087179920)) (node (lf 3195139) (lf 7010591485112017682440) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 116557293027412) (lf 855780693203468336) (lf 117108525670547)) (node (lf 30239992635415) (lf 8412535047308448284716) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 1026930672914923592) (lf 66526426865689) (lf 66526426865689)) (node (lf 3424565) (lf 8781343810401557757964) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 94562295316504) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1026919677798383668) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1080989262411497568) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 720657308937617428) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 85768349646859) (lf 6494019610548032061466) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 128649974775832) (lf 3288653861) (lf 3288653861)) (node (lf 99739700883462732043010058) (lf 1026922976333267002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712696983758) (lf 6789122469836043321352) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647185) (lf 109960223064128) (lf 855774096133701668) (lf 647185)) (node (lf 3154468903) (lf 8486403079600620503068) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 1144030862041055296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244301) (lf 7969876220142187741192) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 1144031962425442390) (lf 8191327247407931654200) (lf 84023517438318590189256710)) (node (lf 855785096552530070) (lf 1053936877918748716) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794139) (lf 1026932871938179148) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 6789149493632830849036) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1035926877187244056) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 954862083492184116) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 9150666049822886068324) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 8191210134026410508308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 7231862355198526914592) (lf 11074183301)) (node (lf 3825606665) (lf 774704904257503260) (lf 3825606665) (lf 3825606665)) (node (lf 182524098199564) (lf 8855392020763685584954) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147495) (lf 7969732104954111623176) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 6442975243) (lf 7969786164642314584102) (lf 3288604689)) (node (lf 16107577488) (lf 963856088607408156) (lf 16107577488) (lf 16107577488)) (node (lf 1761367) (lf 125351037239360) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 1071931485487693832) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 1035953267949748324) (lf 122052770775110) (lf 48929945346057)) (node (lf 35737953542169) (lf 8855401020266358947884) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1117009263874277460) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 828739304229896204) (lf 3375437) (lf 3375437))) (node (node (lf 53330676293657) (lf 1116994970222805016) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 1116991671688233012) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 8190984947447971807240) (lf 57731273498697) (lf 57731273498697)) (node (lf 9059893259) (lf 6493974572352735019030) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 79174032212100) (lf 1053941277911760948) (lf 855771897110446112) (lf 79174032212100)) (node (lf 129205167038635) (lf 6863008536317934354460) (lf 129205167038635) (lf 129205167038635)) (node (lf 1827023) (lf 9150620990736868098106) (lf 1827023) (lf 1827023)) (node (lf 69826438225983) (lf 6789167505832317108232) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 139647305891904) (lf 882796793409601574) (lf 10403094675)) (node (lf 1387139475112869924) (lf 9150620974244193681436) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1777753) (lf 1117021358502264896) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 8781316788803793485836) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 810733698323546136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 9150666019036560490540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 139652943790294) (lf 9150639020528540401750) (lf 139652943790294) (lf 139652943790294)) (node (lf 3359067) (lf 6051225691885624573972) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 109957605818392) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 100062001102902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 666607518621007880) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960491499544) (lf 7010555464011580047382) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 1335429) (lf 810733703893778460) (lf 720660607472500762) (lf 1335429)) (node (lf 1026919682631049348) (lf 1026938369496236056) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 1116992771199860790) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361574202983892762670) (lf 6493947543058389352456) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000833945388945089052676) (lf 900822189384204346) (lf 765702101304426532) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 981870486714056732) (lf 11611234469) (lf 11611234469)) (node (lf 6107619411) (lf 1035940071326974016) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 7969822176946659196936) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 1144030862645379156) (lf 972874283515314224) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 7379535393577343860780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426767385) (lf 1117002666804510792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3359031) (lf 6493974566855176880140) (lf 3359031) (lf 3359031))) (node (node (lf 1279038238836817932) (lf 94564442800152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 1116991671687970868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 1080990361923141728) (lf 1876069) (lf 1876069)) (node (lf 3424615) (lf 8191093040436098662420) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 1035913685531148316) (lf 7453250302382673575962) (lf 1409392645)) (node (lf 3825606695) (lf 1053967664244621336) (lf 3825606695) (lf 3825606695)) (node (lf 129206509478091) (lf 1116994970222854202) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175186096) (lf 7453205256490795139080) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187979) (lf 112159514787904) (lf 90166933372964) (lf 1187979)) (node (lf 7449468967) (lf 918820092333621276) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 1035945568885194816) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162383) (lf 909801896486158344) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 126452897726560) (lf 882809985267433534) (lf 100065692762246)) (node (lf 1515577) (lf 7896107278036934131756) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275482) (lf 8486529206778466173004) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 765688907164893196) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 1144013269854748696) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8855392017465150701620) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 5534653800828964536328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473779) (lf 972858889278636052) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 98960341893131) (lf 6789149504627947126816) (lf 73735)) (node (lf 10920940896786848202788) (lf 9371720694350722990108) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13758980237) (lf 9150548933142830039098) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 6272640657369000624136) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187981) (lf 126452897726528) (lf 7231952430489609371686) (lf 1187981)) (node (lf 3959873587) (lf 9150566931048665137180) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 136347495694400) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 6051198665889813790732) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233365) (lf 1144039659006836836) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120705081) (lf 8634058105779951190060) (lf 8120705081) (lf 8120705081)) (node (lf 52232909938767) (lf 9150621005030519259220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490125) (lf 972854492306014220) (lf 3490125) (lf 3490125))) (node (node (lf 10805805200) (lf 117653516058648) (lf 10805805200) (lf 10805805200)) (node (lf 125908377182403) (lf 9150611980239078457396) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 5903624711100845686792) (lf 66527500755017) (lf 66527500755017)) (node (lf 94567060045848) (lf 8191075027137100775446) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 109960827576454) (lf 1144013270459334708) (lf 909815090625691680) (lf 109960827576454)) (node (lf 1053944578930204810) (lf 7822239228152575868956) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040845519) (lf 9372062984415078187066) (lf 16040845519) (lf 16040845519)) (node (lf 17114579134) (lf 7453250292487068925960) (lf 17114579134) (lf 17114579134))) (node (node (lf 12013723795) (lf 963880280748900424) (lf 8781559997477323096102) (lf 12013723795)) (node (lf 1387139475112755220) (lf 810742495222071340) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603545) (lf 1144050653250650176) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711))) (node (node (lf 102814874558611) (lf 900805692213133336) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824091) (lf 7822239241346715402292) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 1053962166686449754) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490139) (lf 7010456383720266088468) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 1144024264971190296) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 1116992771199598646) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962059) (lf 6124994647185017716744) (lf 131407411962059) (lf 131407411962059)) (node (lf 117656804573208) (lf 7969822184643240591382) (lf 117656804573208) (lf 117656804573208)))))) (node (node (node (node (node (lf 548869) (lf 6442647563) (lf 999881586957139990) (lf 548869)) (node (lf 125905692565667) (lf 963886874261880856) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 7822338321638029361206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857656139946) (lf 7231799291609604079624) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 614411) (lf 954863185621057590) (lf 909815092638990368) (lf 614411)) (node (lf 26941055131661) (lf 9371765730346996776988) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758963857) (lf 109957605818432) (lf 13758963857) (lf 13758963857)) (node (lf 1040449) (lf 7010555456314998652936) (lf 1040449) (lf 1040449))) (node (node (lf 1220629) (lf 1035937874786959432) (lf 7969786166841337839658) (lf 1220629)) (node (lf 99517816152213) (lf 8855247897879028072492) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 963880277863219272) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195179) (lf 6789095450437302304780) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 1035913683047514136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1532077) (lf 9371783757939645825076) (lf 1532077) (lf 1532077)) (node (lf 7181492323) (lf 9150612001129799385178) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 6051252713483388846100) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 85766202163211) (lf 6272640667264605274138) (lf 1597575)) (node (lf 30239724199971) (lf 1144031961552699416) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270277) (lf 9150639002936354357302) (lf 14564270277) (lf 14564270277)) (node (lf 140203907735759) (lf 7969687068957837836296) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6346382602072256233604) (lf 102263910301754) (lf 792723699068698660) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 1080949679992602652) (lf 11879686285) (lf 11879686285)) (node (lf 14295916739) (lf 981901273039798336) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 7453340364479616499720) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 1026938372113596502) (lf 882806686732550200) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 918828887084367916) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 9150639012831959007304) (lf 136903762043081) (lf 136903762043081)) (node (lf 3473723) (lf 7969714092754625363980) (lf 3473723) (lf 3473723))) (node (node (lf 10537361549) (lf 1144008871808172056) (lf 10537361549) (lf 10537361549)) (node (lf 17047216314) (lf 8486403092794760036404) (lf 17047216314) (lf 17047216314)) (node (lf 1603338648727093284) (lf 1144042956669141088) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3441003) (lf 747678908983590932) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 94562295316491) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 7046750217) (lf 1117021358502264856) (lf 7046750217) (lf 7046750217)) (node (lf 8634004080183119200394) (lf 9150485882748046737466) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 113259362467974) (lf 117656804573248) (lf 6789167522324991524902) (lf 113259362467974)) (node (lf 62126769446957) (lf 954848889352650780) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 119853210615872) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 7969903241739952013320) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 131950724382816) (lf 107759119417412) (lf 13745439023113)) (node (lf 4362543159) (lf 9150503889449974857772) (lf 4362543159) (lf 4362543159)) (node (lf 122610245001371) (lf 9150548947436481200212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408201) (lf 7010555458514021908492) (lf 3408201) (lf 3408201))) (node (node (lf 1318945) (lf 100062001020952) (lf 1318945) (lf 1318945)) (node (lf 1017928978064244931) (lf 8634040095779488186420) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15973802210) (lf 6272523563778688778248) (lf 15973802210) (lf 15973802210)) (node (lf 3449251) (lf 1071938082557460500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 954862086377865268) (lf 765699904562872352) (lf 1237127)) (node (lf 58826892337187) (lf 810733701276532764) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 1053944574500405306) (lf 5302214727) (lf 5302214727)) (node (lf 13872496543862660726840) (lf 747672309632122888) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1319057) (lf 131948912050187) (lf 828753597881057318) (lf 1319057)) (node (lf 12550856883) (lf 1116978477548699676) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 1117018059967332416) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233353) (lf 1144040758518464614) (lf 48930482233353) (lf 48930482233353)) (node (lf 136351858475188) (lf 1116987273641721900) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658228184424395685918) (lf 1035945568885276758) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490133) (lf 6124994653782087483412) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 128649974513688) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 8412553067204515938358) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 6789068426640514777096) (lf 66527500738633) (lf 66527500738633)) (node (lf 100064886702104) (lf 738672809240461334) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 286739) (lf 126453166161944) (lf 6051252716781923729434) (lf 286739)) (node (lf 125905692565637) (lf 1035944469373550616) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 8634031089679745056822) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 8191029983444245594120) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 1026920779927552054) (lf 6789149506826970382372) (lf 1663115)) (node (lf 1351106279510458404) (lf 8855274910680699322396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113263389507728) (lf 1080973869248479296) (lf 113263389507728) (lf 113263389507728)) (node (lf 925793) (lf 7969786148149640167432) (lf 925793) (lf 925793))) (node (node (lf 46732801187861) (lf 1117004867103031372) (lf 972870984980430890) (lf 46732801187861)) (node (lf 12148056213) (lf 819749694476828716) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332377) (lf 981894676372734024) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522861) (lf 7453178237092054122508) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 1144000075715018776) (lf 1286173) (lf 1286173)) (node (lf 1417373) (lf 963869282075672628) (lf 1417373) (lf 1417373)) (node (lf 15369789603) (lf 9150666044325327929434) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 6789122476433113088020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 7453232287984164061210) (lf 1335443)) (node (lf 126455045701766) (lf 1144034160575987736) (lf 126455045701766) (lf 126455045701766)) (node (lf 118760746287240) (lf 963872580610555962) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080995317913796814) (lf 6125039683181291503624) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7527046286980775231620) (lf 1080966174479351866) (lf 792723701350400036) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 8043681221830785957916) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1053958868151468096) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 8781505937789120135176) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 1117010364392734806) (lf 101162049650744) (lf 30238650343447)) (node (lf 105015642841239) (lf 94564442964012) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354006221012) (lf 9150539935839179931724) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277119) (lf 7969732107153134878732) (lf 3277119) (lf 3277119))) (node (node (lf 10537312397) (lf 981883680853491736) (lf 10537312397) (lf 10537312397)) (node (lf 35738356162593) (lf 8633995059783214399540) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909249589412) (lf 8855473108646722584676) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260783) (lf 7969822183543728963604) (lf 3260783) (lf 3260783)))) (node (node (node (lf 10000375941) (lf 1026915282369413164) (lf 6125057710773940551712) (lf 10000375941)) (node (lf 3825508361) (lf 7379472334386467536924) (lf 3825508361) (lf 3825508361)) (node (lf 1679437) (lf 7896161328929044070458) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7231862342004387381256) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 119856096297024) (lf 6789194543922755797030) (lf 3288473613)) (node (lf 16107577516) (lf 8855392004271011168284) (lf 16107577516) (lf 16107577516)) (node (lf 972894631594852500) (lf 1080983764853276736) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211543) (lf 972852293282758664) (lf 3211543) (lf 3211543))) (node (node (lf 31338296188951) (lf 139647037456480) (lf 1071967769371164742) (lf 31338296188951)) (node (lf 8120639543) (lf 9150539918246993887276) (lf 8120639543) (lf 8120639543)) (node (lf 122060489179290) (lf 1035944469373648980) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260747) (lf 792710507210866700) (lf 3260747) (lf 3260747))) (node (node (lf 53328528777233) (lf 900822184887795736) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042054213) (lf 1035926877187604532) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 630578719320277000) (lf 130857387704486) (lf 130857387704486)) (node (lf 3219847) (lf 8191048005539336503318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899086345) (lf 1026919680415924276) (lf 7969822190140798730272) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 8855247889082935050268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8634103149472806371386) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 747672311913824264) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 136348770959424) (lf 8191210143922015158310) (lf 1812111379)) (node (lf 12550824083) (lf 9150611967044938924060) (lf 12550824083) (lf 12550824083)) (node (lf 118761685926038) (lf 1117019159478976576) (lf 118761685926038) (lf 118761685926038)) (node (lf 3440925) (lf 7969660049559096819724) (lf 3440925) (lf 3440925))) (node (node (lf 84628054252200188107194376) (lf 1144050653854679160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 1144031961552781398) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424599) (lf 7969669061156398088212) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 954873077803057176) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 918834384642506806) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584161865) (lf 7453151213295266594824) (lf 7584161865) (lf 7584161865)) (node (lf 4295163915) (lf 747680006213517334) (lf 4295163915) (lf 4295163915))))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 6789122479731647971354) (lf 1106053)) (node (lf 1026915284114751620) (lf 1144030862041055256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1026920777310273590) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 6051225685288554807304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42333143932933) (lf 102263641604154) (lf 747687705076613156) (lf 42333143932933)) (node (lf 97318390292645) (lf 918820090991345692) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 963882476215304256) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7231952413996934955016) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 116557561462868) (lf 882802290967740464) (lf 117110136283283)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1035937872303882312) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473717) (lf 6051252709085342334988) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 900814488306286616) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 1035926877187342388) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 1117018059967332448) (lf 15772442819) (lf 15772442819)) (node (lf 3539301) (lf 7969714097152671875092) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 85771235885084) (lf 6789167515727921758234) (lf 872488965)) (node (lf 3825524773) (lf 131948912312344) (lf 3825524773) (lf 3825524773)) (node (lf 99740291179273090748661770) (lf 1035930175722225722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 7010483398720960593928) (lf 1974385) (lf 1974385))) (node (node (lf 385035) (lf 109955995140107) (lf 8191237164420267802660) (lf 385035)) (node (lf 4228243499) (lf 8633977032190565351452) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 981902372551442496) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 8191237149027105013768) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279848181766) (lf 119856096346202) (lf 972878681561825336) (lf 84023517546408279848181766)) (node (lf 828762948696850582) (lf 1080958476085624876) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232909840411) (lf 1053954470105055308) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 747674508655378444) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 1053941275965161496) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 8412670159695316156468) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 9150639029324633423974) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359091) (lf 855765300040679444) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 837768495797583924) (lf 7969732118148251156512) (lf 13221666949)) (node (lf 7046897713) (lf 8412490002516081475612) (lf 7046897713) (lf 7046897713)) (node (lf 1495237412451287052) (lf 9150539925943575281722) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 8191093033839028895752) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 9328918592) (lf 8191147093527231856678) (lf 9731940489)) (node (lf 1466419) (lf 8634040082585348653084) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 126450683084864) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 5534689831825006821388) (lf 3326231) (lf 3326231))) (node (node (lf 48932092846103) (lf 1053967666459263076) (lf 972888577166475338) (lf 48932092846103)) (node (lf 3825639449) (lf 9150548925446248644652) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034775) (lf 1144030862041153620) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 909804095509413900) (lf 3391821) (lf 3391821))) (node (node (lf 87045020344130017658339344) (lf 1144016568389681176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 1144013269855109172) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274597) (lf 630578721601978376) (lf 7047274597) (lf 7047274597)) (node (lf 126452897726475) (lf 6789122477532624715798) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 900799099506311300) (lf 1080962875944468532) (lf 8781505950983259668512) (lf 900799099506311300)) (node (lf 129205167022243) (lf 819740898383806492) (lf 129205167022243) (lf 129205167022243)) (node (lf 1958095) (lf 9371981919621785370682) (lf 1958095) (lf 1958095)) (node (lf 140203773386943) (lf 7010528434717234380808) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 954873081225707592) (lf 909818389160575014) (lf 12013707411)) (node (lf 1387139475112869908) (lf 9150638988642703196188) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332287348821) (lf 1144042956669141056) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211553) (lf 5682272791614206427148) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 819740897712504856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325099) (lf 9372026947921477763116) (lf 12819325099) (lf 12819325099)) (node (lf 139652943790286) (lf 9150666042126304673878) (lf 139652943790286) (lf 139652943790286)) (node (lf 3391835) (lf 6125012668180596998164) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 1026930672914726936) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 1026920777310011446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098570) (lf 5682272789415183171592) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 112159246352408) (lf 792716002487304214) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 1597573) (lf 810733704162213916) (lf 7969714100451206758426) (lf 1597573)) (node (lf 1368103) (lf 1035945568885194776) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1144014369366736950) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090855) (lf 6789095448238279049224) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000834017446539126980612) (lf 954865384644313146) (lf 7969759141945038684196) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 85768349941788) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 1053954470104891456) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 8191183105831576469512) (lf 3449251) (lf 3449251))) (node (node (lf 810733704834072708) (lf 981902375839809622) (lf 999895881279586352) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 837764095133827116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103971162662587912732344344) (lf 1144024264971386952) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3408183) (lf 6789122472035066576908) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 1026915279751708696) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251522628260181950494) (lf 1144013269854847028) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727339076) (lf 1117019159478976608) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457383) (lf 738671709728833556) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 1053928083772227612) (lf 765696606027989018) (lf 2483134469)) (node (lf 3288653833) (lf 1080989262411497496) (lf 3288653833) (lf 3288653833)) (node (lf 120410282221763) (lf 1144016568389730362) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 7969714090555602108424) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 116557292929088) (lf 909817291662245924) (lf 1187975)) (node (lf 7449600047) (lf 8633995046589074866204) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 1053959967663112256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 972852292208869384) (lf 3211535) (lf 3211535))) (node (node (lf 117657878806662) (lf 126450683084811) (lf 882809987549134910) (lf 117657878806662)) (node (lf 35737953558581) (lf 900814489917128748) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224209946) (lf 9150611993433217990732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 837769590141796376) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9150539922645040398388) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 5682227753418909384712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506547) (lf 81370840350740) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 98965375156276) (lf 747685503771656224) (lf 188423)) (node (lf 10920940896786177097736) (lf 810733699129049116) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 112713566560397) (lf 981886979791339578) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 6494001586253917896712) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 126450682822667) (lf 828753595599355942) (lf 10805715081)) (node (lf 12282405043) (lf 1026906483659112476) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 139646433230912) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522841) (lf 6124985642184786214924) (lf 3522841) (lf 3522841))) (node (node (lf 31337759285257) (lf 1053968765970890854) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 9150566939844758159404) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 9150639019429028773972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375445) (lf 999876090070286348) (lf 3375445) (lf 3375445))) (node (node (lf 1319068) (lf 119852807749656) (lf 1319068) (lf 1319068)) (node (lf 117111747322053) (lf 8634112153373526245428) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032807) (lf 6051198663690790535176) (lf 8121032807) (lf 8121032807)) (node (lf 94560952975371) (lf 720658410730946582) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1138699) (lf 1144013270727770164) (lf 972865486348402720) (lf 1138699)) (node (lf 8633913990596238000266) (lf 819740900531290140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214409) (lf 918844280247222336) (lf 13893214409) (lf 13893214409)) (node (lf 140203706269886) (lf 7969759126551875895304) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 981894678989979720) (lf 972868785957175334) (lf 14161207443)) (node (lf 101716973740197) (lf 7379508371979579588652) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 9150503904843137646664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 5903651734897633214476) (lf 3309863) (lf 3309863))) (node (node (lf 120407060603027) (lf 954848888546885656) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758555) (lf 8633895980591412068404) (lf 12550758555) (lf 12550758555)) (node (lf 6510338081) (lf 1080983764853325914) (lf 6510338081) (lf 6510338081)) (node (lf 3539291) (lf 7231817312605183361044) (lf 3539291) (lf 3539291))) (node (node (lf 3557138469) (lf 963882476215304216) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 1144014369366474806) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962027) (lf 6272568599774962565128) (lf 131407411962027) (lf 131407411962027)) (node (lf 117657073008664) (lf 828744801788035094) (lf 117657073008664) (lf 117657073008664)))))))
set_option maxRecDepth 524288 in
private def p30563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x276040809c8873021c21c47a980ce47a23cec7c70f751e463e3879c8edf1f1c3b746db8f8e1b6a3c5c7c70f211d5e3e887568d2f1f0c34b46cb8f861b2a3a4c7cd244d1cd63e687488e571cd4395471b8e6a1c6a387c7350e1d1c1639a87048deb1cd437a46df8e6a1b7a3bec78b0ef91dc63c587708ecf1e2c3b3475d8f161d72379c78b0de51e8e3da87a88f3f1ed43cf475b8f6a1d6a3c9c7b50f251a663e986988f331f4c3d147398fa61e62399c7330e711e263c487b28f0f1ec43c346fb8f621bea34ac7cf0d291cde3e787368c971f0432547bd8f7e192a3dbc7bd0c951a663db864a802b1a6400a46978d2e005234ac69500290e761b781bd056e0e728d0c08d23410a76046829c888b023c22240af811202ba055c089015508b6034822c888f023c223444b811e112a118c069046108be034822e846701a41194281811a0a0213cc08d04f109ee046827aa2db02348b6427f811a09fa0a1c067028501f6032807c8153022405440a78112029a056c089015905060338140827f019c09f407980ca01e28b4c08b22d1061e0458186830b022c0c2418b8116062a8bac04b22e903660d480d8a4cf37bc0ca8dd0a4cb165c01a52638e2e1c2e3da870a81b303640ee52618a4e19a2397c55f0aba1cbc1cf525f8aee15e492ec4ab0aa1496e310867e8e631e2439847538e661d4a370c7cd0dc14966011802f0459495e076814502654956045924aa4a7360c3438cc6a4a3037c0f146c38d0a2aaa05dc6c301751bf602380650df9493e0259180a49b012c8cb524b81d2492623a80c694eb47cc04f46d194ea0e6454446c180ba02ec02e822d0d820c4c36852478e761a9a922c6e30e79490e227848e8f371ee43cd524181d2031a914c3bb245148fe074923aa47b1cf43a5c7cf0e9548ee04680c68893023c22451e38596031a39fc0c103c51af605d91e30269001e05d86bd0d821f343e186a70e7e01cc0038402889b023c226523980d2031a91bc317110148d606082d4a46700dc04f52318912031a669c69319a51b1e36380baa45f1324296522d899214ca915c05d029a04d2914c5f508711b463e186d0a44f1af405d472f8e5e02ea3dcc7d10f72192a8c2c05523094896230848ea447017401d841f00e51cbe36187b10e5d476600a80bb23b21a52384c7890e11488603384e9027d1d163998744a38b471490451f3a3e602ea90fc1ed04251afe35f80ba8d9300e402e80d1032201cc3648110a43b036c166521b81e604f6033813ca42f01740659216a43319941b55217813601cc90ac6ab0d6909be1b7826ea4271a2c68f51f9810a09ba392c7d10e491ae638487890d710a9604480db054a47e2508c0e503c526de50889b71776042c5364a11942204240868acc942328440878988a4231c5c381c7b50e051dde3e88776a41f1a1c3498da68d8b1b1405d47618fa21d82906c2db05ed482e16d8372a4130b6c17a46c98d921f3c3545207809601d2902c477018d47c606b91f0a40705cc8fe407580ca038c03a421d80ce0872900c30d042547f616d91fc8d571f0c35551ff80be02ec8f18138a3fb0bd48dd83728e471f4c39151fb81ce078a359c7cf0d65461e32591870f1947e602880a68e0f1f3c38351f78366064c8fac0bb013a47ce35e87cd0d6147c60448047014d1a763a280bb0d3a1b1a8f7c6c1017547b63e1873ea3d70eec26e840a8da31b4409951e9809201d28f3c08f08e6031a8f0d1e1017547963e186d0a3c71b443e186c0a3c31b0c8c681328d9b1f3436651df80d20ca411646e78f621b9a8eec2031ac91b8e3e786e2a3b702340f682808e771f3439d51d98f9e1afa0c4c08b03111bf606b80748da71b4c3d886fca3af1f3c36451878fa61eda13ec08d04f91bfe04791868d371a6c37f47a58fa21e9210ec32b0279085610a801d04394756215807a831b022c07d818ca3a701a40f5822c80f7019403d51d180d207ac11751cf803e00cc1094077809a01da8e6c08b0319472e312867a8e430f7c26546a38d461c828ddd1bb0e4507d60fa81f70ca547262948668a38f05cc0cc51c58f8a1c4e3e88712a387039c0f051c18cbe100426f51bfa31200d28dec2c916d91c763e9871ca3771f4c38851b9893612f28dbc13106391eee3dd864a8eeb1bbc3b1c7c70ec51b7638c816f0d431a8436e46a58d4a1dd429d51b58a7a0dcc8d9c77d0f161ca28d8c75f235f1f4c3ba51ad81ca0b3234fc76f0a761a7c3bc51ab8a7a46a632587790f8e1eea3b5c7d30ed5469e8d18652a34b1bbc38ac7c70e29468e01780310b3546860fd827a89c3198c281849582621382246c48d018212528cfc4f9233b126425d519b803600c41f95199811a07b413d429d83da0a7413c519780ca038403a519581e6047a8c9c11f005e08628c8c0c103b9463e3a0918d8f621b4a8c5c0c3018a00d28c4c1ef03e2194a8c3c47908994616186811ea30711d42b9518181be45fe03280748f031f343c0517d96760e1c61f517b967245e61c38c3ca2ef11d4249517580ca038403c517381ca0b528b8c08f077a45c203bc06501c610a403b517188b611cc222516f8422082401a516d83e609e23c7c7d10f1d45ae2198540a2d3040c0c351678c9a08b42e55165894e12a401a51638aae458624e853aa2bf457c2808505190d457e641851719714576112834704b9) (ReplayFast.packedGroup 6 0x26140868ac8941b04240878a0c90cb26cc534810b176d20b63ec87f9021e1f8240ec865103a043441648658216042443253b180ce04fc01480c6a75f01a4117802b018d264e4c9809912ed46ae16e8173235534f62c285871a794eb63128678a757128c32953a9809201ea9d3c3cf09821d943b487930e36169432382f8a74b0f3c9d1c5850b3d4d4e320864326a54e8625584f2a73f1104231539d8b1216aa9cdc75d0f294bde2d685ab00b24bda97dc58525f617da9ccc3d707ce00d29cbc053015d4a06047808d25014e567309393a1ba4e4620990dea71f0d3c11290e6a71b16142d092f5a5ea1e5a9c5c10705f14e267be88b0a70f042c9ad5385872619ea9c1c91f1246156449a5381811e022c2a7537f877647629bec02b04591ef63de937b8ece12ea9bcc7670f794dde30f863c9ef73e3c7bd81931dc94d0e9a187189e433de4790836f1ded4dd62d093738f261c5a9b8c2d902120bda9b7c2d905ed4db630d87890d894dae7c381931db94a2605e92889def02240458ef71e414da6312863ca6cf07fc100886e9f1716142d04f79811a3de49b38193032a3e2a9b3cf790112023477081911e354d9621985f6a6c717942d053618b0a09a42fc535f886614ea9aec5250cd13d86047808b1ec1219e9ae88670fc6043c3fd486782160424433535d8fb6207c086882ea36f198c8db535b893213f425e53599f1237741238f98a6af161413484330bf54d5624d850f021a4d4e25e935185ee4d3e38d87689ec312942a84ef7a6960c5c7b08fc9032e3bda9a6c94d0d0a25c29a5c089011640447bb81971e051c9e3d18726a6931e4c2cf534784024c1281fc26902e640fa7bcc089011a022c7829013032e3de29a2c08f011612ac2b68552a673023c04692849e4302240458f099e423c227c8c451097d251e3458689128d3c8699c8f91032a3c82392c7250e3d3c267849018a6871d9c25e53418d1620da99fc68b11ad4cf6477869312994cee34988a69efb1a2c4534f099efa065c78453398322064c7734f27832a3c9a99bc1f3045d07e60fc81fb0ca54cd6055838f01514cce23383bb081648f421c533188d60eec2de840aa65f16f4204532d810e11a43a4532b84b209548735329819e03546e0532787020612992c297264707b413c532180624c248b2812084ab0954749824321b1095612b823d04aa39ba98fc06709e14b7625592dca63b16142d2531b80b249d295ac7630f4d0c8695a840286330c643218320a3f30a148fc53198a6e10d298ac28726294c5e02a8124a62b026c35c91f8a62706ec0788174a453011491453118552084a987c10123991af602f86bca61b016401a530b83ce0a248fc53098b26194a983c46f0b6e1012982c5830b414c0e24c84f709794c0639c878ca5ff12ac2a6412981ea0612091c1290036048a390c4a50e414bf625284caa5f7167c97cc78b0f4d0fee2c782070b590fc61f8801f07f502ae06e80aaa5ef0ef41f952f58e360bd2979c4a509994bc625284d0a5df0fa426852ed87c64bae25184ce877f19342d685ab00b20efc1f952e989461332973c2df06214b961f485b0a5c746ec90652e18b16181296fc4410a954b760c0854ca5b7163c01a52d98ef21d8c25e52d78b1e163401a493f894a152a46fc8df127d4b56087819ca5a71c8c37652d18b1616b246fc69311bd4b3e16d8374a59b07440cd52cb8b0a17ea964c49b0a811e6e00d82128def1e6c2e041d783ae1bdc04d52c780a602a21cfc36f073d4b16186805504313f3e7e781bb25893f3e7e78fcd0386411a7e7c1c1037a07147e752c5837e06f480052c38d661cf2960c0e724914afe02f84dd0f86463c09c52bb807a017c06692bb0f764af636686b09fef3fe420c8ff6a577065c04d52b98b22181295bc03b0826101495ad24700e54ace31d84770c5d4ac607d813c8ad715ac957c4ab0a954ab607d8184a55715148b452a983820c5c09952a7830a0624081854aa54b10b403e52a38c76124a937c63b0c6649bc31852658b324992950c38506c54a7e31d82d4a53b166c329529ba4560dc294cc3c107e54a5e3ce87790a754a563138678a52700a409e5291805e047a90ad21501394a3e3168678a51b19dc2bc528b843a006c8bf5289803245fa943c58b0b554a163108608a507019c06352818b22182a93fc52309461c8293ec3b70805188e31180c6a4f7135409f527981e6050293bc06724091bde35986f6a4eb0f041fb52738b16182a938c6cb0d6949be2c885caa4db475c089526b85b60dc2934c03307e9495e8c48216a467137409c522b8e56192a914c4b90225489e33b857aa42f00bc1095201a312086a8fbc6990e211dc63b887bca3d70db41d151e98d46192a8c9c0dd08c202aa1e0c3c1077e194a53ac04922fd1f4e073848e8fa31c1c39646c180d21b023e7c08114e91f3606691f684df021413747c7810e48a23e1c46923d51b2607786c88f83020490b47bf80aa464a3ddc1b524ad1ed60da922a8f67020491947b180aa4802039c05d00e505d60418174813f020404f40a181020282138c08504e105de041817682f7020c0bd440780c6101a202c0630809026e040809a886f021c21b440380c6100a205c06308151026031840882f3020c0bc422980c208a209cc05f027104d602f8134826f017c09b413380be04ca21ac0870869)) (q (ReplayFast.packedGroup 6 0x44a68968419226d449e893841f082644ba893d127083244a2a08c1af014d503e03490df048e44ba089c19702253c96a07901d032a3c92a07c19703223c32977c4a325dd50363458816a47b48f421a540b834a047aa04c40d0a65501e011818707124732a02c68b0d2623aaa01c203241150069388ddd1b76064c6ed5271a4e237040ca8e14a4e3065c0c88dbe822702749388112a383160c8e04e3180e217842008ec2825f019c0328e30825b04bc09691d8a7ff4b0c04e53dd86c24f7295bc3b7256d4fee42d820311b1424603480651cce424412590d2a7f308d411c8e8ea7eb4bd49824ed180ca3b442de8ebe902303140338579102215da8c3c2d90406160c9828661230d4f969f293f51242146447d53f58a06141c48153e5900a1fcc27f87fca7c3019c25184eea203222c112893c9fe3019c0328ecd1c1e136c7604fdd82aa1ff23eec7dd0cd1204625584ee8fbb031403380650fba4f847ee85790a4a4f8c40888711c6321147188ff11bce41860a78dd89fe3019c032815b1ee305147014e3180ce21140328df91bba052471a48718046005c8304845908a05940a681591ed521164228f8f02a63d8a422c14702be3f5a408d3e10fba3dc47ee93e3018a15e429284d500d2019c438881102b2051c7ef82471fa520463ee93e11ee203147ee857909aa14949f18ff110e220447ca8f990832243434388b49023019c408884490e33fc49f1806900ca009c00b88711bba37d46f08ded0b7621142088deb07ee4f5c46e81d5127921c69f1806900ce019401288711c5e390c71d8df90b7603b4880881d071e0e2413c83a71c6238dc15a81e903820c5c369c2290da604e2880c0bf07160c2416693f890e301a40338065004e005c9f28845028a04340858dfd1c1238442dd84111c0e0fdc9eb883b90e20e3441d4ff18046005c18581249fbb4f847b8910100ca4f8c7ee8ec11da639047f884c91d6e104442251019ee24f84011801727c63f747f890618242401e1c681249fbb3f740a693f49fbb019c80690071fba10644224ff180ce019470790611c813dc69f087dd018a02fc29385290af219ac7b881e327f53dc606285790046005c7b8812506c23fc27b8c06700ca3dc47079061828a37ca7b8c06720c205647b84ff1818a15e47f883a922024ffc03380651c1e0c5c75553ff9fe2019c830824720194fee03380651c8241847ee53e3817e078a830c0bf029a078c9fa4ff1817e01a403380651cda3fc40a681e320c124ce499868512414f863ee88050d0a206a94fc2351d25440644581d51105212e38982f6908b240c3f981d5116920969f18804902305340ac8f7308323db23f4c92103aa231a3f2c0690c4a17323eec7e50fb91f862dd8de08fbb031405f8017004a44044128845100a07443ec8493071a1f841c78389059a084c3ee82790fd218f416181ff213618841348810908b07540e58903106601c405f8065002e00941c6886b071e0b34109884b058607fc7244825916a234c3f68071039a209405f806900ca005c012838d10b60e3c1668213108a07fc7228e59223f09047245101817e078c034806522021a4c45a87ed00e238ec7178e430b7617ac46e93d711b14406402806900ca240c0388e3b1c5e390c2dd85eb113f24f49eb893a8fcb19ac2949261113e0d84880929f0fc9440633d90d7870a0e8a3f2c36127f601a403380650fca435c7088ed31d2639bc33b8ead075e0c5c44150d780d2435c33b911f047e440286bc06721ae08fc7fc9115029a4f8286bc06900ce3fcc86c90f1029a0ebc3f647e586c24fec034806727fe091c12c90d71fd219dc0a6838521a21f943f683950fd14ffe034806527fe19dc73682411d214ffe034806700ca4ffc72f8dfd1cc60ebc44188c702621fb29ffc06700ca08ec1208e491c023a1c18683171bca05143f253fb817e078c0348065070a0e8c33d929f27f64fdc9fece2f048238ca9fdc06900ca4fea94fc0bf253d4fe6034806527f24fee9e68e42a7f301a403293f71c5e08ec71653f7848e096482d53f580d201949f9d0611c82091c84553eb852e0b3244fd261113d22963f092090fd120b640e882c913f0cf405f81e306c64f9c45293f311a64fac45f4857913e215c08687e8a7e7008c00b812527da4fcc3498914a7e74fcc3498804a7e70434349886aa7db01a40329358914b4f949f688a5124221ac40293f1821a483438c876726b54fbe7d68de5048e3e829f6c69327d7231c3f6885b112e04349e893e9a69e48329f3c06900ce0e84173833aa7cb1fe448a81d5117d4f8e34987eca7c30c5c3f253df847e08e485153dd80d2019c16f8336a7b74f6c1ad835710b54f6e3f083530fd94f664908693118d4f5e03493d58b12172a9e9c6931169470632f877123814f460869302a79f0a041c3827aa7770edc2078402808f011c9dd51d5809a47529e6d06b047e418a9e5c5910b8d4f2633b8634a62b0ef422246e981de06540bb46b78a8a4732002c1f50459000e1b78287000a05d4001800f2629001637486e70e121adc137800501354f1e29b817aa62b0ab498a53c5837603c409c53c3895a4f061e28652a77f0ad411453bd834604a22b5c43b0ad54eee06b8078a77311ec2fe83c5088d4ede3d185f6a76b1e8c3bd53b38f321c425dbc13f0675283634586890d1a336a432c865141a) (ReplayFast.packedGroup 6 0x51409a918d0d9e10340328e3b018a02fc2478811125200f40228dcf08c23ac2494c44f0d6601940338e0901da01a4733805b1002373c2308eb108ba24a475e8e7b077221c2494c0bf002e029c03480651cce24a414d8e51046a3a2a400c197100124a605f8017053e029a408c44f23ae1acc03280671c1238ec0a280ed00d2399c02d8017004a063c1c788111b9e118422e8eb11d7a01141dc811110e2021c00a82f31cf6079413d8e51250e086a438c08503d21a52408c03d1003033404e47e9804606841bc81848faf005c012830926211ece228809c8bcf00f4066811283a7074c0d545dd8b56157632684d083a7103426a806527ca3afc29887dd0aaa14b40338e09020e031405f848f27c638ec0a288050aae2004252854b08b613420d5c40d018a02fc034806700ca016c0118017004a17740d585e70f66123c227900903a63ac47048e671bda070c9f18e3b0fae0c2c74b8811023e373c0c78389034a02040668041013a09e471186b11cf603c437082b502ee15743e647d780ca4f8c71d8871283614943f487fc83a7103406280bf092601a4033806503a637ac7328e071d7213742dd82411d1218ec43885cd284624a4292942683a7103423680c5017e123c227849300d2019c032805b0046005c1db84111bea384426e93e30386390c73781d30c763a4c157830b1d2e047c6eb81a5010201043e68e2a83a701a403285cd2846016c15e85bd127a20343eb840b23da074c8f750f389461342804c7b30bce01944198e989d2f204474b500580d2172a768c4111c211ece768841f0f6640149f19082a00b1034768841f0f66179c0d585dd224e3efc2aa80670046005c804814d100a401443884c50a4a1ff41858557023e20040d2854ca00b019c2998531098a13ca768c5e70f6601a48798247228d1ece3d984190826179c0338ed1029a4012768d3e320f51ece2f3841308321ecc03490f5047e445c31d85cd281245323d9c0c5017e103424945e7a85e06ac2f380651da2177403387b309ba376420c8f728f671774768840d22221064888844f08da031405f806900ce3e9c7b9845b08c2124c0e18fc11de60eec3d9933128651ece065808700d23e9c02d80250e7a47b43a586b323de10dc3d982b50be60a0c13d8fa8a2230194227846d00d2019c02d8dd91bc2116c6f783bb1bea16ec3e1873d0e9610d429a8537280e376a87cc0671fbb19342794f6d8712061a768c1ab081a17742aa80c5017e123c2f3845b1da2130c2a5846100ce3db40328ded280e4f8ca15814d1f293b4603280c5017e123c2f38ded08c2019c7b6852d27c64e847ca9407029a50aa210c7690e360bf20d5c5dd03563b442aa931f084201a47ee84192177447411f90fe9fbb155498f842100d2446411f90f89f7b438c11f91109da306ac2ee8555263e10349f2806900ca3a3c73582411d9d136620a841b1d61108620693e4835701940d584211bda50b46f844218356108420c84171f8510862ee8555263e019c7b68fdd1f7906ae2ee81ab2252155498f840d018a02fc0348067004a505c249863b0b9a108420c841721fe402c8ad84dd0b7a24a2210c06909b2108485d823921f1136603490bd047243ea0d5c555263e103406280bf00ce01948a281ab092618ec7688ebf1c1238ec26c857d12413b4603485cd0aaa4c7c0338065245a38347358ed109ba24a2916c06509ae1054490857d1c8545160328e991d3a10547504fdd89b23f7220ec41d228a10848a3441d883a48b28a4c4130832105c8a448118046005c1c58810a853081417e9425a6e6169aa0bc2a30f615046160823f212106ae0118017061606ac08f54098b7a20327f8cec3081e3ae274bc0bf002e504244fcfbb1d7d20461c7811e8bcf132443845dda852227c2f385dd28621f740328811284a20ce75084111d2d17762f394291066177420c9409282e24f22eec83328521f744a480651fe224f42ee94371d9d3fc620680c5017e4f844908ff10af21f942495409880250d27ddceb508223b3a419c871113d179ea1487dd129201942f38833122a14447dd8ebf228a48b620f91529f771f74a0448339f7620ca49dc68d129120ce44f94290fba019474c880500ca4f8c71d88d306d6072c08d88329023103491645e7a8521f744a4840d0bce24542888533081a1f744a491531022177449e45e7a852227c3ee8949285e13241f4893b0bce454ca1bd4290fba25242829435a7c22482a17c40d018a02fc2474fbba85250c244fcfbb2852227aa15cf811f2a06c4a178eea913f3efc3ee89490bba179c44f4fbba852103406280bf00d250ac20984191f763e9c7e28493091e113c22d8fc1282624f42de94339f8e18ec11f8faca86301c4402542f83261f62a15c7dd00ca37cc032942b285b10546fa542b80ca37c420680c5017e123c227849300ca14cc29892ef0946134422d8def00ca01a46f08ded1bea504c2dd895312c550a63ee9404a84f183403485b70b9a17c44b154258fba506aa11ced508223aeaa10c5890b59254e2ee85e712a5507e32684eea53f4a7c737541d81061f32a0dc30b06d55066342896ea82f103406280bf0826105c8a491590926123c227845b2826455a408c0c5017e454424987e51021505638982fca8270eec23380c50b6a1f942bc857709aa14d491e840aa25344a42108417225d))) (q (q (ReplayFast.packedGroup 6 0x3ad69fb93cc9d63177c9c74ea9884e48ba74fc1c3257d0e7e15b839e914b193c4524e9784864f7a20ed14908393a3e0df93c69d1311bc997426f856e09ba3e3c4670f8d1f0e03187c28d93056436447c1806e1f02400c03d1001034e06993289cff037499a47bb80be1eea2ffc5ff234139d623984489c4f112422384a51c3f0ef42684deb8afe07626e9c01f1b9711cc2234a578106021496745cf9e2a3c3478185bd0b9e237a4b1c2050525254e0c086e0927b0b9c199493b821a4d6a494c20326c5249629184ca8643175c9a34007805e006c10c4001800e00040068320923300bc1c181f5071212ac0c348a587060e1c8d048718c9e172a203c3b7080d20ee06e80ac906707a49df4811895615b4276480d8ada4bfa405c055024d1fe6899913b0bea442a3fbc3d1263904be0978f27203d058e0b18dd88fd316242e347d781c20b523eace431bae384495d8df48f9b35741e88d408d6f040c35b47b5885a011a3a4c1ed042d1b86252854c8d2b194c1e085498b2a00d221bc1f304f50ffe08185492399088e33c83a683a711e42a38576835703ec10e41138226292c1018a56822707fc1008a68822307ac118405b9be2054c7b7402589fa140c2848d54802b0054088806700ca00942098ed0804b044c9f1806700ca005408881ab081a031405f806900b600940e98dfd1bf20ffc703848f0446113c22d8dbd1c1600f40cb84670776200435886e10e6a10d421b85350be6501c6fb80ef03661f340ba82b506da0a046ff41d380ce10640348ff3047208fc7f381d31fed0ffe0338065004a021404080831bfe36f46fb82a106fe09e200ad3e303561d240a387d50222106420983ff002a03b4083840d018a02fc03486950926135487985330fba41ec87a81c308da034411f86bd222e0af431d914c8e930ffc0d581110e92051403293e30f6a104471c474987fe005408881ab081a1a543eb85330fba1d242aa90f88faf041c879474980ca149480287f9101a16ac40583cf0baa3ae234ac6950a611a5e24d84ba87ff103400a81110356031405f806900ca0ffc41281470f6a1f5c3a487e927c638bc2dd89630d2e254a3f4c40d004e005c3f493d707e91fa620681470fae130c06280bf00ce019422787e909e64f8c22d8493282638f23f4c40d028e1f5c3a485308faf009c00b83f727ae01a403287b50fae16ec9f18e2e8faf2464086810b10751d2620685250fba13743a489250bd61ed603293e31c851d2606280bf0d2f0fa424746958f6a1f721ffc3ff03560514a0681ab028a10341e4801509ea04440338027002e1f742aa84dd0ffa149487c84f307ee1fe42d6849709761da438d81fd022606ac184882d071222921ffc1ab028a20121fec5350ae50a9e30f85cc853b0ddc14e4227842616c20ebc197019a075a097c19703223c4200ac1ab002a051c088812f0aaa137498f87fc825f04bc00a81ab028e1f7440b412f802a06ac0a3868b1009028693686ce802b06ac00a81110296136c03387fd09e2155440287dd0a2e205a00ac1ab01da0444083840d00ca04bc00a8e3f036a02841ff84670ffa04d476393e10d9e0a9c3fc86b31d6a0f2c02287f7100211746e940a1825e01940d58107002a38fc0348e6b0222103406280bf00b63b3c2088eb5054e088c7638dd30776490c1134015881a031405f81ab022204bc247844f00ca03b40f0818f0d2a374c01e801509aa0ff436786b30142027414180cf059a3a3a1fec06500d239ac95481351d5206ec3f48e26802b019408880bf035604bc0f086951ba6020401e80691cd603b402d80250d2e3b348c1853503420e3c1c48e2704f206ec3748e7f0dca1b9c0f491e5002a0ff409a4697822213749ec469580ca10341118fba852f194419d412f835601940a293e31c7d044e08981ab020e4f8c097411380ca044c08888330356019403381131c0603b40348e610222103402d82231b9600f4a17844f08b63a6c23383bb044e38d414b86cf25521a5c74a81bb0fd2387a14bc08100d20194730805b004a1d2c359869510e210dc0f28e750be6392c13d8283052e027c0678e848d2f044c032805b035601a473080671c0610341118dcb285e113c088845b1d36119c1dd82271c6a03b495481351d2a135426d84dd1d3a3a7c3ee91830a5612943f48550844f00f404080ed036a200406686b50d62479434b8749044e04ca111c0c5017e4892089c06f224e10340888419018a02fc089913308b6123a089c111083206ac03490e7047e444c11c90b100ce3ffc076803900b6021c23383bb0fae1b3c40890710f7606d4089822323dd204605f81e1071e0b323ebc06921ce02fc02d887127d6442a3dac4dd0ff91b2e0e184dd02690a9e013801708b645c497983f282234f8c08841d3854624a2088c1d3022201a482f82472105088649d88d28227479407687bb04421a5a088c1d300d2044420f87d721f50446153840d018a02fc247844f03a606ac0ac80d1007201a4033805b10223fbc79b90fb01da065c40081130d6a1b2c8f281110f6a1eec12982d905ea4d3c8cf481183a61f5ea07823f0472091c3eb911b054642f23ebc9291022429a153c1d3054e503c3eb893c854f02fc153493da822424411c90a6854f0a9c1664929802e00941848212902302fc16641d380ca019c70481ab03a64f8c71d81b501da) (ReplayFast.packedGroup 6 0x4c43b486df02d519ce0e88457839626c222ac387086219cc9d6943f071251a422b845514a62b345658a7d15322b2453182050b0e1d6222ac3870ce651a422b943f08621d545288b4d1a5a303c6ac8caf040a02643ad84550e2d2946a1f843114a232ac5948c9517e2081404c82d908aa1c5c1a082f494a350fc2188a5114f61a4c5a582050132115438b8c0d0eb70b6419f82f488ab1d6c22a4a7b8b0a2d0c58a8c0694a31a4c6a64755870e51a49168457870e19cc1c4943f275a115c3aa8a51157e29645798a8315da2a941e882050b060b6419f92f50b4929461c4843114a22a845268a970b0a2daa528c431287e0e243498a7b0b0a2944589810d12e62dae10287f728961e3253dc38915bd29462c28a5114f62c56102875985b20cfca2a82f48eab0e2452f869314cd115e33993ad070e10c43aa8b150eb2327c59a8ce319d60f4410280990b06115c9cd85a48eb310c4a1f810f0d26364c69b83d116c6026422b875918361c548934b27892e2daa58ac3870ce61d54087943f08622c545898b2707a23ecc38b8765098212fc27a86490932204417d820516552c9e2c28bef164e0b64102867905f618345a2d3b70e2d2c4ea1f8431168a0f447d987170eca130425f84f50c92126440882f705f60cfc1028b12968b1a4c2c28431168a081423984470cf20f0c1e2860d0ca617dc16b87a70e2a0bea5b5c3790a992c562188673275a50fc1c38755021e2ea458a8099031e11cc22380330062007c10d80af024e07fc76e4b1596d6515c58a4ba99a7a51545d44b15962a449c5984ba99812449c64d4b8ba75a51623aad3ad08621d545d78b0517b22f7c1e880990b06115c3ac878b0ec6167c2e985d517c22ea4334926109ea46745e3475588623e6c2c28b8b07a24f0404c84570eaa512e3cc9452a7832bf47dcc69316052e2e5c5869317593e6e5ca869317992bc69cd93a295870cf43354abd80a202ba339c67324d91d7607082cc8ce70e243398ac3070e51a41c383890ce651942188f9b157a2bc410283d10fee1d743ca4f9d8d262ba27cdca5d0d0a29521a2c2d9068a0bd2339c67322312d261e193c08ce70e1ca348f271f722d24218810f031e512c3438c9b040a510c1c38473088e00cc00f83c3024e086c2a68f9d06f219cc7cd4fb9969210c47938fb928970264a2592be9f73328c3498d3a9f671d6c2294b49870e3c9c5a4810f031e51ac3438b3107a2510c2398447003e0f0c1de81270a9a3ee41bc86731f6551ae1c38b3b0d262da25a4cb490d0a2d12a25c20507a2512aa34cdcb044f00cc00f8226a8cf161c30985f695f303a41664ac395f21a145714abd95861a1455e4af195e21a1456f546594e61a145335463840a0b6417d5461892e12f2113c3c5077a089aa2fd44728bb1a2c3468a9ea8b7043c3498d9f183a161c19f945526dd5166087868b0d1a2fd466b911728af161ca2ac7170f46514e2fb860d0cf15146028944f81ba02a2a26c7670981512e3fb939b08ad51261738652a827504c80fc68b203d511e573869315511d763ae8452a88b32843498d38a88712cc0c1854ca883080c982543f874219f2a1ec3d123394c261739308a8772a841e78a94a8731a4c34288f2a86f07440e58a30a86b11cc2264e1f811e00d408f8e1ea00b4014550543383a22622a18c031089950be00f83bd2367134407a811ea0bf46cc1ba4fbb9f76417a6d4d42f0d221a343498da8a85f50bc345868919b550be67c868f19b9509ea13942d8d161a34a15c68119bd509ea1386870d2636b2a13ccfd0d0a3372a11c4bd283713d433451b1821e46c29e6ccd119de33746618bfd09364f32a09ccf50d263692a07d40f28231a2c3468b92a81f2f543498b9ca81300c400f8124a7ef007c10c4487890e031a013c02727ed501e32685c6a7ef031422653eb8ece1e529f2c3c5077a16aa9f0c28103f607b42d653df87c24e729ecc0fb030d4f368b182d90b0e46a29e3c7c50e261d8417b93c38c9212f28d8d16323624c0a9dfc0e709254ad695a84bca71f4f0c226536386a6108425e535b81d20b529a3c71505f94cd6087810d131d4cc61e1803109e64f0c173813ca65f12bc329532b89364b248d884baa653043c086897aa6232a846648bf71976043c1a0936f22c61c543bc52bfa57e1a1c3498d98a57f33a43428cd4a55330fc3428c3297af1a1c5eb51bba59e46ec904526da4da4a6e34386931aad49b665486851969490e3498d4ea45b2e343498bb4a44b35443498cae9b57489434886931b55489691286850d06336a912ccfb0d1e337a907ccc523431a1465c519f83da16c2793cf2717ae1a1c5c9515b879e467a8a6d14d0d221a4c5e9514d972645263478b9aa28f2f0c3498b8ea28b12145d15119a41e446466c4da3a28a1a4c3488da2a28b33643478cf2a2530b6c32f858325352f461f085b097332e643498bd0a24f0cfc9b751198d0a33da88bc34526dd44461f690f9841e16c2879c79d0f4d424663686871865417e6aa868d1951407e3468cd89b5736ac3438cdaa01304340878982a00b07344f14ff7821e13043ba81989fdf10842604fbb8d261a2c6594f378a1613dc6414f278d261a145cf497583aa25d278ac1f905013c460f982809e1b1a3c3498b9a9da3142c28684f71a15281e2808a0680070ac40014ec780d64caa06fc0df00f9)) (q (ReplayFast.packedGroup 6 0x4eaa593c3bd00ae0fd2582c69315cd2bb635c809e95d708145b44a4ba6ea0bf23d5c10725e51df6252831580b2015426841138226489418a838714960e1c08983150efa4eb4936477d88e611342188aed0c1a4cc43be924319591df62c385f70f4e1eac3c5877d15d61a4c653916319492bb633c926c95d735341908b4a94db29b413d48878d1a1d6e3498d5485ef0b9c1c14113862a1d6c17b8887287e4eb418a8431252a113499883c3078a0e1c1c4865305ae2e64575811319b2333465f91b11549044e08986930e2e366c5b1879306412bae6c28d931ae246c45764add89362a02534ca6927452a061e793a514d34dec3ca42f785ee0c543adc38714950bde443943f275a0c5421883870eb64a541c48679089a18341e183c50ca60b5c9988a8115ba16142fb87a70e2a080c56182f482271a4c17b811314d10bde087835305ed2b7656e869326212b7660b8d911af23594331858709362f62540c6790c1a4eb42188b4d228e2e4c5ca8b9716f22e4424c91630b0a19848d4475b862a221ca1f8a81252a113401883c30eb52ade6cb869319cd2a06a078315110e50fc9d684310cf218341c48aeb0b0a17dc3d5877d160a2a0456c8ae722c62b72540c10f28b62a0455b8cee960b5164a2e4aeb95ae2bac6d8866118412bce34684fb19712bae56b8d970d264f3256bc68b0d1a3352564c7890e852a0e6698d8294f7043425e4a6d8b1e467a443c8871591294669486851a39221e88c8387062a221c525c2272869221e443838714a123de08589bc910f0c5473a48758212282a41fc47b0cf11dbe346868b165d1d6e09e84f28b874d4426045bf89321a6222ad44d0f290c5622a83150876023c2df88bf246116fe22a8a7b0b7e0c54a1f843b011e170c04788872461170e19f8485091223dc06345bf862a29ec22a86790c1a50fc9d6843117762ee45be85870cc217dc3d38791090a2e845368bb109c710042f085be862b29ec22a8389287e4eb4a21843b087e023c525848514da0c542e184e315ae20fc5528af31506198c16c833f0cfa2c541c981fd0eb61c4438e82250635138e536943f021e138c3b78bfb191a32fc5758cf48edf043c3468c271a4e35d489384f909324d0a2e1c87524610c5653686790c1a0e24a1f93ad08620c542e18b0515362a8c3b78a76960b29b433c860d287e4eb408784e315022adc6458cbd19de2bae27c84992686445a55bc2d9021e161c33085f70f4e1c543ce91170932330a540cbfd17f22fcc2c3849909f62ea22e1ca6d0cf218341c4943f275a10c42e18a810cfa19a41bc84f50a9a125c32685ab07921a4c25d8a7f15c22e2c3af4a818d1a2bd45428ad90edf161c33082d909322f622e1d43f275a10c45b584e3821e19f4335866906f20cf427a854d0c9a16b42d581fd07923fba18aca6d0cf21834a1f93ad08622a045cb8b79171e2e242c386610932100427c85f70f4e1dbc3c8879d09c60c542e14a81a75a19e430684310d26503c33e866906f213d42a684970c9a16ac1e484bb0eca1e8c2fb8587179d29b64068a5986f219f2525c45514f60e24a1f93ad070e2c145258a6d14b22bb45528af3150608142c1875b0e2e1e4c2d085d5090a2ada525c6790c1a0e24a1f843114962a042c285f70f4e1c543c58aeb149a081498e848528752bae3498b4314a92a0633c860d071250fc9d68aeb1502161c33082d90bee1e9c33e8b270f392d0e1028a698eb629fa525d3ad086229a45258b4314d52c1653d943f275a0e1c2188b05021e2d145e38bdf166a33ac5fd82050b06198416c82fb0e2e1c443c98699260a12642ea85d3197e32349308cf497bf043ca1f8693282619f41bc854d092e306c89387190ece508a5e3cce30d26364a5d7c66105b247dc8934b45821e19e4306943f275a2d1433e83790a9a125c5d78bc719c22fdc2c3866105b22f6687985f6975f043ca1f8693175e2f1e2c285f70f4e1d8ca114baf821e4eb460b91270e2e1e8c2fb85871b212ea695a85f69717161c5bfc2d90cc21a625a2c10f275a2dfc5a285850bee1e9c38a8b8b1672518c5fe4b4599ce33845fb8587168a445a5bfd3ad16d71a34a2d4b05a87e4eb45b58bdf16fe2c145ec8215046608042eb8225212d2dae9d684310cf218345a68b9515fa2d0c5cb4b4d8d2610c47dc8bcd179e2d0e2c285f70f4e1e2c1904b2986a226a258ac5b30b5a0fb496d48f7802a23da53dca7b24d92c4e16c82f494f72b240478455288629ec242843f08623c9ca139119021e2c54589868511a62ca425592ff0cd60df419e86530b1e162401a8cd707da519c2d987a703fa4d1a589cb151e4e043c0c78cdf1926142c59492ff02e2048c0ef8b1313d92ca65669426962b509c793810f031e1a1c3498d1f159a4bfc334817109ea048c0ef8b1514752c4e0e68b12962b072c589cff71f3210447ca4acd8a5a19a253dca7b15930e24361cac90d862a7a564c6871f392afe086897c94f729ec88c4a97a7860bea53dc38708aa29467938a51257d298e3428bf494a3043c5288a63040a509c54b87170f264c741e78a7b0d0a12146434a9795860bf253ed3eb0b4129ee66f87170e321e4c3b3931d26060f3c90792611925298e1b6917d0d0a2cba528c6870d262da4102835305fa1c5c3c9931d079e2942529d351127529462428d1e8eb31da436f816e8eab) (q (ReplayFast.packedGroup 6 0x4eca0f54cd827613ba8a8c13b066d3b368ac915108323b32a65d491265d51ce0458089017a51caa64c58d07ba16aaa53d4a70b65531e05e919ea98b05640a28e00a987530c28b851b0fe9530e404851d120923d6340868d11e9530637186a8937f0e5c4df54bf894a12a48e654bd80ae0492614cc2919f952ee2c785ac8d2f2ed434b8bc8a8cf519c85dc35d21750d7e1af89ec851f09a41474b5796ae2d9a7b8c8451c6a3dc46f354ad84d2527c9d9d3b30bf1441e1b590a28f971c6c3e58666a13f0f7425384d09e9b187c3034f41811e52b2797cf2f220e3d3414490aa9e5f3cbc142828b1e813cbe7978287213d2c361cc8397161952e623a8578a96f02f416654b58956194aa59c58b2842187c9928606a96309a41b8521f809a01ea8d4c58b0b5a52bc90f415f8c9e07bc8d4405b80b6057c0a48e0c8f3700bc3cd54af80b216aaa56c3bd00693dbe32785ac9c7f112c2c683bd0b6137c671f8f971be205347b754ab844a353aa54c0ed026938fe71f8e0d02b23f6a71fc145028e38faa53c3f30b1a16b2138c5f504e152961e18444a28f04fc19b5135a26a4cbc8a34fbd9f7a3a7285dc35906be26a263ed0bb1d9d30a663e8395185113c627a84f109f1528e2c591398c1607b4a4b513585be194a891d123226a19d489c5479896605fca3c94a19c3e1542a3cc54b0a9a111c0bf918a9d2f52443294cd3a8f2334a742c39717c5305e7428e4b1d2e423a4f8c9f1182d527e0ff9208a93b0cdca4dc0ff0ca552662729188a92f09e4305521f8b16182c90f85aca92b0b8c1728034a9230ba4a48519380a6464a193c3270ca5524e2738652a90f030431a4e85a90e3a12a48c2eb0069523e23a848ea22b4454756823f21e1523670884dd1d85522e7fc84dd22355226a4489ef0a363402a44c5150a1a27d28cfc48f08ee18f2669cc3d07362ff25bccb7919a6467c6aa547182fe1542a37d47128dd521e12582351cc152162138668a9073a84889823f21cd520625782eb0ca551fe32883328a23144462149d7872a275a9dbd3b71452157c50d4a2f945e51f62ab8a269d0b433c74b8e848003018c0005467a8ce0d4c1ab89eaa8f751ec4e4c34706b62722a3dcbfd069a27aaa3cc399072e2faa628cc4f0abe314212ac25504b6095c1228e5ea8ef03dc07c8652a8d751ac86782471d0951d616d82d917c951ce0f181b0a8e30d4c1ac8cdca8df2f541ae8b92a8db08946cf433986d60ce2a35c24104b239821a5c35906955096a1284fb284a14544ee5425994a14244ed4d779ac2292427e8d768d3f509417a44958cc61274219855f0d3e1252a34cc8317da04c44ec5467973a0d6c4dd44958abe127424a4cff87a233fa9d2c10d274d0a569d2829499ff0f3c67f48b5802a22d26b2ca310a1235929dad3b522d55196280851b143950eea1d82f4a8c7194c2a4c5930a91516e2848a3aa7830f64268478b8f161c5417e82f5020e191c9e084d09faf04c47eb54598a464ba22dfc5bf0f191fde1e884550fed515e31293ad249618f2a2ac7350d61514e3498b38a89b18342fc544b874250fc33d86270ae5197632e86631add43ce8798710a88718942e3543ba6e64c72a1ac6a50f19158e05d87870ac550be5f7867c8f3b0b64331879ca84704f427753cd8a4a4ba29e1c3610cd54f061e485a4a76f15642ad8a18995f32bc2a853a58e1e1e5a9cdc20527194dee28789d8a6a31c4c36c45c1844a17029a3c67b08fa19f2998c01d005e0492243c47f090d4c469da85f6a5eb00cc25a52dd897e4fac9d152db85b20d0c9aa4fb99f7235c295ac5d52609114e2198452a4870814589523183aa267a916c3d114d148963468c98a3ef27843488a36928b251434888d2a3af013c09251b3821a3fba8d8c3630cd5170e08685c2a35316ac02c8212a33f1464681517d8c1a155433c5147895a45ba88cc0ff0281445e2568652a1eb475c39e50f3a35e14f27fbd0f523aa39ba7dcc7790ec61a5a7d9c5550fb93e762aa83930cf9138624e855709c13e6e9cc85aa94a704345294ed195f218f270fc479088d36165c5868b0d1a331a2d7c5890b5d360e1e58c869ae3126c29e4d3d803a00cc1f94d378b12194a696cd3b0796347a694c56d25b92de66948cd296531434288851513e90d2e5bc834b16512de61ae8b789a53143c2898d1c99c7360424d8d5499c33ac466b4cd3947227ec2858a14995f11e42bc4ca7817a030c2494861802a218227cc4f91da227c450a80251a8d13e66578ca709f132be6a28d550a0a3402653c4fb0a22341a27ccd1d09f235b219cc13f0671327e224883f88f220fa4d6c9ad136214245e149ad8a3614044d64c9b81b60b425abc9a50a062d5a4f8c51b0a02145c4f84c17982e142428e8d06982f27d42828a1a981f03042b94c0985da0bbc01a4c0781820b424ffca21086627fa5fdd43508c52fc61b1866c878f0f1c01a4bef8ae611f433d4be1877a111a5efc4c30cd12f660ff82f4977746241094695806a0bb434a4b9789462e5a5d8c1cd03312ea6239843ba7ca111a089d3732609009e089843b004e0e24239844d006600c400f83c31c3d254e0988ef88877044c252854d12a650bc6e5811312a612942a6843b011e116c8d9801724612e5e29284ec971736045bec69319a12dae018801f023d2d362ca8652968b01c40b74b4385ce) (ReplayFast.packedGroup 6 0x54a46b6552d8a8e15ca351cbcd04022c0a18cc6a3063154ae10181ff16c154a63498cc28f43191c17a46a38d461e82a93c73b0ee5549624283f6aa4747dc5195247a48e205aa90cd01021e2ac2963c0dd08c24b1aa8fc0270a9554762b8929494e32b440868a70aa371a4c6cf55198d262ff29dbd4d10ae528be9db8a2f1475545e16d826906e954562c88606aa2709d413b82168b8319842e055118c42543e8a7863caa1b20fc21d550b8b2218a4303550984060d0416c938c87870f0c2a1844caa0718349c251f7aa0647daa83c6290b8d49a600e9268aa0b013c0575503aa0253ec51c5501a886193431291cb0cd653fe2e694fd86520012a7dc68d13c153e61069420a9ef0fa426554cba99600d2a77c47d08f24ae22e4c6290b9150d625594a48637089416e831aa6bf2ccc6758269186d4a7e9af929f1cb14d7e9af823f047242ba9afd097049643628a7d24b0cf1448624d858507a2167c2199434a227015c26550f7893a4d7a7a6c5911e993c1e87b8f07032a405a07cc0f501f21532492c4a3124943f630f92b8a1ef065c78350a3832e0644781501ba24216ec86d4f8999e230dc1cd8bf884af198411294ee847b095c7c4823d222608d48734f899f12093411d90ce9f13428c120908e84af3e2412b8251048a42327c4c23d046e092486c4c1784aa305a11ed0af212e08f48584f239e4643dc2db90fc9e4716ec2dc914e9e173c2c0ca81911e453c2e785819720353e067c08eea9eef3ddc76f48a19142043c42c4f839dde3e0c0c98f969f033e540c98f809eef3ddc0c98f889e0f3c7c0c88f069b6b3e6477981931f0917b62f68db4a9eb065c0ca902097bb07fc1008bdc8bdb177c2f485ed1b5d36e60258bba9b6b36e46da85db1b6136e62eb85e51b7153c69be80c6a9cf0964a62c23f1e711efe18687bea98307d411754199cb2105c85e540d81e204d29f6d477023d4f768c492c4a7b73b0429b8ebc9ee705347b953d38a6a061a98fc1f904f13f360db8fcca59b0eec2338404a54b00dc039523388e62f82880c0711be93f6e00d8fdaa0c30b741b9415b82b6418283fc7f3298a3792830c1c7108a41847b8496f80b200d41ee896ea00702140418f049fb700c41fa4f69806600c417883c08d771ccc35d4f6781c64a9255dcae1130e07545514aaf95762ac42ac8aae9ec707cc1164f4181f604fa574cae903aa07444c04ae993ba073454d498f931e337c4f681cd1555263e4c78ae9039628ea4c7c1d503a2263a30bc5b708162b2430b4ded88e218724ccc4410aa1212e086884a92df016410d49338456084a1e2c64d0a9a15441e28e1e8eb31d64260492f88f2111248ac915133a14344cc491d969e2d9c28789a4922b146c28a8b4a8ac3158405d491185ba4b341ca86ed0e460dca47dc0591e8122fe2b692ae90fb16f42dc912e90f3068c0c348698c0221a4300829904f921a61c2802690af07d41184825807203bc0c880d102ee5304039481d88da4eea40bc4670776100a0fdc27d04f207ec30247fd838648ca3f9c159029a3da23ecc58b0c0d0c76310863c844318843034017a7b6201411080170d1624ba00bc22110d2005447d87fd100a1f7433480170a52244408693e30afe4fb2110c2210cd22092110c221102e209418e887d10090c763ec81310fba155433e8393100a198c00a82d9063a1c7c38993d3062614a49b787dd0aaa19f440e91eb0712215a3ecc7dd0aaa19f418980150fe6005c29487d8905b48349a793028fb3201405f806703c61fb41d183890fb220b40e88f9509ba3d8a412c805281a0884098831300d2019c03283671c063fac1238ffe9037080ca1d4221900a205c40d882510f221f448188b511064f9c44b82210a524fc445f49038d26201243ec69310b521e64028503100a02fc2bf81e300ce3f6c26e907e90371f741104817900a1a2c40b40178046005c2948124902f24cc402881710f221f42ad87dc902f206c40b896f100a506440280bf0fba156c0f188f103aa0d5400a894527da14a4086891c9037205c4b788050046005c09289030ab6245443e8529128a0d5c00a4817900a205c40d87dc92df253ca76866912dd253e3428804929346940cc481b9036156c3fe494591f6156c486492187c616aa48ac96f0ab624ba481c8050fba5062469c147028a390a445c2db0d3121ae293931e900b02fc03480670046005ca7689490fba539c00a890324c2248444593dd10d6472440281e3122a049408693ed128a234c7b3494580ca13740a68dec91a7019c03294f11ee5222e4a294ed1292539c00a890324c224843ee855500ce019444588d30cd646c49f18805026253cc88093ad0752253c1cc9003048e3812a79c06900ce01946fe8ff31fa6094c0ac8fe1061a3d9aa78c2471bb153be16e8395063553b63328220a9d704c47f954e98c9e0ceaa73c8d306ba0d4c1a3894910d64f7444554a987c64e721cfc1bd073d50160a294a884435014110532181e604fa48cc033264104b602f812c85db0bb448c51e180be4782a54c1b52951539602591bea9c7072c3ba54e1809201e2a6fc78f0b4d5376087920ca9b7015c1f954d9a38e46949064ffd8c4e031a3bac49b021612f43ba91c69d3b016c7d78e9d028e3ff2a6bc05300ae06c2a6ac0c10c61534e044808f08c55346045808f0aa1227e20e889ea99f))))) (q (q (q (ReplayFast.packedGroup 6 0x19a41c28525120a1fd443192db11f110d60478e690776119c0458e19005a00640bd86e50dd647b43a984348aa7022c70c81bb011e39a41dd8467005a006426e85370ad21e143c191ed0e9610d62018435081a104422783f51cc904ae047808d0c15024e949802b0462030c04685f30c6a024c09584090b7622444b3839b1155102672e85f51ce104ae73b85f51d5d024e0158231011e3a9c7058e691e460c5c448400f8aa61024049812b001e205416380bd003200ac374864d09e60ea49a693c30cd608641d38ebd070e0b343a184dd126a1a1c46547439cae39b411a8e908dd3172c00788151d7a19ac4474553801e2054047808b0dd2154c32685cb1d7a19ac9a646e9902a04d2049c8150186024c20486e90af11c261dd84670822114491e84048dd3023c045925c88132054204412d818615e2049c00f011e023404580931c3639f46ff8e810a6e1c22049c093001e00a4096813d011e0cac1988e9b048a39a2096c815001e1c241638029025a10cc374814106560cc42e585910cd625aa374c6e90e1300a409e808f01160cac19885cb0c9a154c33589388dd30eec23385b50116135420587430d361c241d4412d858e16d4374800f0b6a0b1c014808b025a1d0c34d8709027904b61dd84670b6a00a4096470986260cc44198e190a6e39b2374c3bb08ce00a421a874d23da04b693d840a81270b1c707808f1c160eec0458df708da14dc0448dbd0b6a04b421c8435089e11440498ec11c0d04b60df846d0e9a1d3c8f686e70816101437484d509ae10446ec8e0d1d52381a049c08f1c1602246de802d0032024a007c815058e018c047808900fe00b400c808d0116223c437929310fe04d47e7812d1bee36f46ff8e0f1c1614dc23683bb001e10d4049c44f08a219a4703842707e9003e15b853706de1d443a787530e121b9c3638e8f02f2024c007826e8813030c2bb412d90de19ac949887f0b6a0224014808d011604b46ea8e291d020dbc15b84090e7a1c1c371930b2626395c0c78195230a37ca204c08f1d920eec233808b1c5202246ea8063017a00b400c840b080a136c20684111d9a3adc1fa83f7089e13246f9803d03c65074720412d8b6a023c0168019011a022c23684dd025a389473e836f056e1efc2058409076e103475983f71ec22e5c9c147bf8116023c712808d1cfa02246e8873d0e0e1b8c98593131ca6063c3df9266825b16d4044808b0f861cf43718893025a36fc1b780f11d1d224e3e187410f0e463426e846d038202340458e1b01e214dc9e291df073615a2096c5b50f8647b423681c100c6030c03f808b056e04b48f780cf1c3a4df493785cc90ff16d4047808900fe02340458dcd1d4e388473b81351c0a04b47554135811e030c045925e825b06ec07883bb08ce137429b8e9f0f864ccc39e87410dc61d2c8c68e8f02ee10d409a826b04da025404b812c90df19ac045808d05ee02f400c802b06c20864449887f10de22a43f588591136080c45381e303aa38b2437c01900560864046808b072e236c437885e90ff00640158219011a022c4ae88b310fe21be101886e912700640158219011a39dc0448dcd1c9a0a2418980bd0052006411d824d1cc63a1c19682cd1422381471b92bb071e047c6f4488f902a4d32437ce1706de391a40ac969239620546e7866b05e6472c41c886e90ef06f4001c193000521be05e8019011a00ac045821905aa0d8c17b89571c8e09347394815a39602f46e7866b10de0d841c282d5102a256446d888f11520b241ca8e86902b00a409e85e50bd623a44498815115e24241ca92611c0a04c4496486f90de179443b4dcf9b9e256a4b4c9690cd64cf26e3c8ef0d2225b24b4c2c712d2371a8efc08d0116386c6ff8e811d1b1f0c9228e8e9c1302247048dc923f6034a704c0cf019a47ec7194969811a38244b4808b1c36477c2da831306520cac2e68dff0cee03c474f8e8092d320e405e801900563a342e686770c4a0b548ef8361287e08644abc089011a0aac4b485e512ae213c13488a892d3214c4b48269115d477e95083a29d1b00ac8ef4e098056477c04780bd1cd21734312824105aa3a326e3c95b1b8e18946e7c5e512d9371e01591df0b9925c66e38e47051639ca41cc5912a0d0b1eaa088390116388c0468e7b017a38244b88dcf0cee1894752896d06de22c41c388ef05a621541638e8aaa8b0dbc7525237845a172a75ec329075138260458e23011e55126e7c08d1cf6023c75e8ec50b8e17d42c8896a907319ac0458e230112373c00c808d005638241b082191ca248dc1558a111c760e3c0c9881f040620e291bd4b7049a3a2a704c02b045a399c0458e23011a39ec01480190476394410b8387027a0e8c7048ea506de48daaa0d54127b6175c3358019005608bc733823b044a3944447836104314f6e2eb895a9d8300b400c890f07f210cc7b0893892e325c4061808f0116253492f808b1c46023c76093db0ab624e449884ab0aa555162a793db1271550e76285b91ccd55064b289550052006401585eb045e241c7339261047604fc495880f1ca238240988219278622423cec49d08661e743d385f68abb0fa42ae92e4aa7f00c4258953d830a1542a9dc08d011e49ca87cc3ef21f154e62c7820725c954de2b68678aa6b1a2c65c55338d162fd214dc29b23e154c604580c6aa5f) (ReplayFast.packedGroup 6 0x153c01080c3017a53c412384350752023c046808b082a409c86590c90a6e228c46783951111105601080c3017a53c412384352526022c1d48fcf00ba023c044807f082a40bc8168f031f9640ac23484190196137415b869d102d105694983a9048e008406180bd29e2023c20a90ed1fda43ac29b84dd08322404930891e886b0ea4046808b219a43bc20a90308813091c12c825321190b1e233937e8127527c931828e801f02f400c917f001e024c16385690f0a10d44b285e1121654ec3c188b112d600ac117808f011a022c37484850482243c73486e5086610247318939269a19dc2a74435aa761e0c014801925124f0c335866923f61d4421a808900520064015808b03620e3c3d881250f5b13242d94785801e1e1406180bd09211e1665383e129a51e0e06181750e9b18d431e47438b763b122b4c2c7012602f401480190ad24a249e182cd14220e1c3a8838f086b047c21a883d10e6238440781090e9910d600c8029023e00ac1178743103e10d4335833d011200a400c808b24c2472409281b10e86219c41b882f105a20c23a8d33b113515a605e82cd07160dac007953b12d60b1c47780bd059a0e2c43d83530ad22594015822f011e1d4489585f5256644c23a8c5b70b764acc87447438112022c93887e10dd518c69a58f77032218760ca8f188ad30b1c4b2802b045e02f40448019011a022c3a8918114ea3de40d88840858f024c00780bd0b121fa42e582c705aa003c04987e90b12172c163863b0fd10b1e94480bd011200a4046808b0ad24e74a1086250c3a0e2c1c383a7071e4d343359185064a38240ed8d3717be0b1a30ed53b00320234015821327860e144b588b110aa09a473982c311dd15a6944953b0186023431881750e8615a44b5896d1162215416282691ce515a600c802b0cd60d8410985690c3a21223a1c589017a0224014808d01160e2c15585ab071e371c335866906520c948c28e0903b634dc26182c790ce37a46f28dbb1bc6377443b8dda8127003c16380930e8652da3a8ce7b0b7639723a6c1cb1bb91d0e1c591b106ca0e1c1d1802b04622254477887b1162259419f83952035024e94480928dd73c947c0409381260e8c1c38385003200ac109856923622152374ce8b0b76397a30ec69110a515a6044808d025725c40958dc3050a3722095c28705123922049d33d001e4a240158093058e08c4470812b0cd219ac33e833d0ad2226c30e85bb0dca398a2b4c4f52a76030c044808d01160e141c18389114a217c3288829238616b42d594d124e207f41e485731fde149446142c7805614e2049c00f251200ac04982c70a73162491b42c78cd64a4c01582310ad20b1c34988370712229a163d53b011e0224014808d0116063c8e192710d2622344a188a70cc2161c1c28383114a21b432882d70b5a449ca6891850e2224dc77b8def0a721a62095c00f2a76030c31a802b046204acaa14093801e4a241b682c70c3a154c007953b012604ac4af461d811a022c73d95451c4504ae2dd812a8aa716242e591d328410b1e334867d058e193427285ab084e130c29642c78cd219f40618021017a53c49ea866b011e0224014801901160d8c0f182c70aa20e342b98525024210d47bc8f0924e20dbc6ed4435907a178441542c7811e022c9308551285d003e944800e82eb023404583a105ed003e21a8175001e0b1c30e855327b51b96046808b1cba0dbc70c45538b6e16ec337831301120064046802b011619ac1b0822f0432391472e8e191b8a39c40f382890aa6398c1cf87d104dd154e337832b0cee37f42a98e6c8c3b23842b4c693128110d60ba800f086a15a44b2896711560e9c4708397003200ac9e1822f0432185e731823b1c9915a621a800f058e16ec2eb802b12ba22a41d388db072e08bc7314435801e0b1c00c802b070a0e1c10d84350b76175c4279367045e391221ac01900560e141c3821b017a25544398851040a08bc166817ba23e39120bac00f058e05d409585bb12ce1a1c470412b805608c4061808d0116397470c817b0c6a04ac32783a91cc60e0c20ac36f113622041cc88b282f700ac118808f1cd202342048e710b6e18244af4175805608c4047808d0cde05d40bd8e5d1cd210247388467077616dc15c861d12aa257c3d6928523da25842f1840482f719bc0478029011a16ec4aa8965112219a40bd84d5028217ac40781311bfe382c70982b508ce0eec2fa861d15924c1a0bdc5bb12aa023c0168019011a24ac9308525120e0fdc20885e31cf23acc75d82b508ce0eec2fa861682eb05d42dd895512ca05ec4959261082905ee2dd8891005213540a0880f0262179412089611c024ce49594175805608c4014817512ca2244334817b125605046fe8131101d10562f5890682f700b400c92610a4a241c1fb84111cc905d6015823102ea4a4c6fe4175805608c40478e690776119c0448dc5011638640468e5d0cde018c061807f01e206ec2a98e6d0cee398c15b836f02ea13542b9853502f61bac3738753017610e406785f32566397a0bac08d1cba022c70c8e6306de0adc0dd80f1011e39a423380891b8a018c05e807f086a105420688170e7a47b437191ef02ea03340c781db1c5d10560468e5d01163864731836f005a00642b485d5082a10444ad89271cd6399429283f68ad3242c44288fd113a)) (q (ReplayFast.packedGroup 6 0x4a32493c25b1de5247e1e0930c923b3b941968ed6922b13a47a049139dba24361268ee2921309345088ee2920f11e41e1490184823bca47fc45b246523f60078ef291f347ec76d48f794223b6a47acef30476493476e48e98b7a0edc237840a91c74b8c90548e1818e236e23a92948a2f2de4a448b290a3a145c50548bd94721a4c4f548b38d1653ea457cad7156d22b6a298b6691573c1c7bd48a99f1231dc1ca8c249147308c674839518e5224e4498bf7073630d2449c399072e2f9a448cf8907320e5c5f4488f911e2c3c58d839b1675223e5868b19072a2c8a446c6e913ae27b2374c6e9139522266698c28910b2fd41cd8c329103245448e487f8aee285a20ac49d082921de4c1868b131921ce01981f70b5a0fe2437c3b7260d1f363e68db0826f06d426d813690b301641fc485180ae049a008c0110805212642490b121ce08e475048499092091c11d8e4a9093423c1298e60849f093c84b825b1c89093e12782511cdd20de4c38acb021a29aa3eac7d5106e37241208dc4906f091c12c8f328fab3d3ca628dd684ab0954a3594828dd326fc4e041d381a620ac37487d503a608fc42441d383a63ce2374c6e9048e09647f492bb1e651ba637482411bfa4aec6e246e9a0fe1ba46e48197130d20ae75a93fd1c8515de99a88f714e514ee0af821488133d9c0bd42998476091c72d426784ce413c1238e2c84cf094c11d8e2e82b7126c96c853a802b0e5c1cc8be4800719a44158003002a18f430f94c109ca14b200ac0e9059a0a642968f4d09ca5302001c6691ece11d400a881f000618ec074948f0aee48ec2208608800719ac0bd800306120d8a069d3ef04ce37d411f8fa6800719ac0bd83090c7a187c2048669105611d400a881f062614b427284e910a2123c3e980dd02b6497c2fe860125ee51241d380d300064fbc1339115037a3e12069c17b042a0a0c0d88865106e034c83588499e9e4aec7fc4837836221243ea8eb529ce08fc0e9d2bb1fe5056e0e9883702b60cec1c3838f10a704040c2485188ea1224a98847510b1212612c85eb0bae49c455a40d38bd6175c4fc8c8b174e1e1455a4003a7de034c13391151f323bcc7d480031f09099e13382411bc1102633586691056207c185852d02461394274838f07124ea44288853250e4f744398125003a21bc3298325263e181c31d817ba53e2124204817a90df193c4374873905619a4335830b10a2048c1c4852d09d2207c01780f728ee21be2c883a7045e0cea42cc9990aed214e02b94bd0062214a428c66b061620ac091838910a2015ca5e8f6910a751dc2c583f690a34a1c334866b10560c2c0918389071e041c19e84f5103e214c02a885090a74a1c334866b10560c2c0918389071e041c19e84f5103e0494017821b10a320c4428885324da4afc793868715d64e9a429c3a519aa32a45c98cdf17ea2cbc61983cf040a0e6c8594851a4da4afc79386850d264e9c1028b3a909f0e64742482b903e11d4415866890934a7c12682530476397a422c49d09bd210e64e8099154520f60b991b482b753a40ad483786f20e9a0adc65328920ba4a4b4149908a3dc40ad8ddd029237e2418c83119261a4c68f48318d0e1a14643482fa5ee0fc2415c5250af120a600e803307ed005640f87dd0aaa2014033866b067a005448689450ab213cc25588fe903f4ce431095111f6619e240ac58726c91fc63f88848901f203c27d850d1245203e4898501122d1fd632694428fe7126c08584bc8fe320a447188cf117a226c3f1c269011e0224046808b01323cfc782843302e622b2097c12f1f051f8634688f52672238a007c00f0fa31a3499f47c387d2534a3dfc3e312491e0e16d93548c63006401582188ad318bc33c441588664c4429d4267848e09647d040f18c9e171a010d06d029a3fea007c00f267a094c12c8021017a0064046802b011619ac1b080f104ce0b3410984152046426c194836f2149099e335836104b2091c05e808900520064045838f023e076c13382a30f0615a43f1881f03963e3478e8195202915a6334825b04a6096490487190ece18c400c8029023e19a4044808b0dd610642b48785839604247c64783817a076c00c8029023e0224045885f10521fc40848f771f1a0cb43f94267817a076c00c8029023e094c044808b04ce217c41487f102121d469b58f7484cf0064014811f04a6022404582670fc6207c0e586e59e2e403c0ca8f8684cf19a412d825324121c643b382670c631f6c038882b24c214a441b883127a220ba133c0190052047c334808901161bac20c82670ad31fd4930852910121ffc43393030ff5099e0e581091f0d03c61298259017a00a400c80f1070e0e3c44d88590fd6047c0ed8823039604247c682a31f0d03c6129825900ba02f4047808900fe0064046802b01160b3410984152046429c795909b215208bc196832908ce0eec065803725023f8c17b90a5115a06ec0788843056e099c8ec4135817a076a010c66b0042030c05e94f1048e04d43348569074619f41b1869d071a00a400c81210c611a760618f610a4a15ca318c0bd03b60224045863107464a4c414882310421f6c1ca8fed028e3e922b4d2a10cd5105605e80190056105209ac021018602f4a788019005604d41c28387082b0b341098408826b04d420a4435895615e220ac08f0116) (ReplayFast.packedGroup 6 0x3c0329204826f01348bf400b9de6102c0058edf120223d4771400b80164cdc8e8813680173bcc306800f00ca00042e6800b009607ac01a85930b8d002e30685cd1de63b7409b800b121904de77980771dba2574775846f1dd210441db84050e7a1c1c071800f1dc2244c0f3923908e6120c77682d1050609c207dc04b00f503c60a68165123903962c585b0819304fc09e84e7064d02ee06888f880bf1064983402383724cb2009c0e9240900263698ef2800300c477580131db20404081800108ca11bc23684671dea3bc4776854706ee1132000c0011dbe002477880131db2008c48092551dc5003623c952c80030024778800d00263b6407d8ed7026e03ac0118029005e4b0423a8edb018e06d40718dbb029a000426a85730a8e3bb404386c08003002477880131db23bac07d8ed7026e03ac35e8001010e104c7768ee90a8e45c2006c023005203249244009805e002476f840700123b7c00680fb1dae070c77584dd00263b640818101026e03ac07291ff010a021c7708eed07023c443018652801b3b9c77580eb01f63b5c05d87fd0dae1d148f280091dbe070c26e805f026e03948ff892d001903960098ed9020653042da80f0817700240bb8ede801303ec76b8009062e039477340099dd602ec77a85bd01f63b5c0e184dd026e03ac078800923fd039605d8555062619e41d440bb92023b8c07d8ed703863bac26e80131db204dc07582bd017647fc0f28313062e3b6c77380e5074605f40ed40bb80263b64018802f010a021c77080bb1dd907964808ee3057a03ec76b81c31dd6137409b80eb0d7a47fc0a68313062e36ec47e8ee6839f180414040bb88f6180414081830899004e05d8edf03ca008c0149241002611dc77a40139dd602ec76f85bd01f63b5c07580230052073c00980c901e2031c18b847508e63b9c7788eed23d63a32009c0bb1dbe004c0f2c9011dc5004e07d8ed701763b7c00983171dce3bac23781bb026e020c02f86c50f12073c2de83a90cde186c31b935a80273bac23780fb1dae06ec09b808300be1b1c3a286c50d3602ec76f85bd01d6478411489010026079477184051dba103403891751b75073e775846f01763b7c2de80fb1dae06ec041813701d6008c014831301e247fc26e89011de2492c77140f19dd603ec76b80eb004600a406480c708ea11cc7788e9f1dd902ee4aa8ef3004600a405d8465039d02ee07d817101e20af476b81bb01063bac02f813701d6008c01480bb231a05dc3fe8ef108fa073e12880c681e303c42e3864d020905de017840681f700a407d82af075a3b7a07dc0c101f63b9c1578edf12b636ec9458ee5048a3bca07dc2af1dbe018407d8ed9010604dc075802f037a05dc15e839d0dce1594232847d08f61b1c7758ef11dda1d4c29b8e8f07760dbc0e784388acb0abc76f8029075b3bcc12082471dc624d46dd43ab8a9a11321cec17701f63b640de8083026e0abc76f8061057a02ec014802308ca031c4ab8ef12496038c771823f1b750dde2fe8652857b008c01480c9240905de07d8ed9037a0abc76f813701d6008c014802f1dea0af406480c708ea11cc7758ef11dda16f433a853702ee1ebc3a78ded0f8e073e2f993cf1dc105de23a8ef108e63bb429b80b50dce1e1c0bb8565031e073c8c88eda857b3bd407d8ed9037a0abc76f8061010604dc48491ef23da0af426a8eeb11d23a24774840d243e250c6dd42bd92123bac0a182af1dbe16f403080fb1db2020c09b81bd0d8a1a6c07f80fd003600bc18988330452194c77081e512024f3c76e8ee30b16544c99242af81f63b6404180ff01fa04dc92c831306620cb43298ee71dca06f4775806312aa10dc2c88ef5057a3c442378ee1055e1b14398839d07560eb447b8ee2855f006c064917f124e36ea09bc02f055e04dc116425181d2038c3698ee2826f0ddc77a8eeb04a20abc075802906260bac4b385b50b8a18a43158437265e03fc2598ed70af63bc474f8eed0c0204dc7704967855e2556017822e86ef0944157802f0c1a0ddc95c822e86ef094415c8ee10c061834157802f0b8e08ba128c2af04a23bd415c8ee11e220afc1bb8ee68273255409c425188ee09424aad18f102d0af617580fb06620bda128c2af004600a401780c7057a0a0477082ad056e3b8c77389351b7625547798edd04a2474a15ec02900460abc018801b005e302415e8965845e10de2e28652857b00c40148023003630241b682af01d600bc07f84b3020612bc76b844d1db23bb415e85b51dd60bdc74692271de10bde1c3843707050af6118863507424f3c17b42af80463b7c15e8ef508ee0aba09bc137056a3b7a4b0cee304b23bca47ec06501c223f416a8ffd075109c615c827092bb038c03e495b848e3bca4acc5bb1dd5255e2368eea921311bc775440b8b6e3baa006c00d1dc2102c2da93368da709646dd4407862608b21e1c60707850946194825b1dc9002e0f98f6304a2002a09bc2ad05723b8c77a80e908ee48e2005c0e1045e45fc76b804d1dd216d40058edb1de60c4c7b38eef0836054477584db026e463c20342519de60cb477291970096094476e400b9de6493c4848edc8013002400586d292ab25540718dba92ab094c779494581fa526a4a1c4191de524d603280e1018d24b604282b723dd0abe15782b51dc648fc770492b88ee))) (q (q (ReplayFast.packedGroup 6 0x2fa65bc8bbd17ce2fa43468cd70b06308e10188e897d3174c5f4868d19ad2fa6332800f284e26fc6d44be7870e2f6e3458bc18d1a30ca1f0c3e1250d2efe4278c48977b19945dcc38b281d2ece23b8492974f2ed413889b0970f53d479481911e252e1654a810913b10b4e314867b05a654525bcc38f0d1a0e2c332868b281e517408489e095a711ec2224281a58e0a0243fc089055515de2bb887f15a604245e04b298c9e193409d810491eb05cca6e91a511e928261fd8f9a935f2e1c549810f18b11b463688397872e2aac1cd8a768297052c504810f135d2c3e5c889a90eea2e32538c33d142b4fa48dc4949a41a072c4a449bb937629c40858109177d26ee50a898d021e26ea150c387071e20341509426961b04142a4409f819a027a47bc39520c10e5e1cb8395150d0a861c78387101a0e1c1c5838f05424d749368f270d86228c0879261161a19ac19e920d0e321d9c587941b11ed2c3e41883cb0e9a1a146514b0da4c21a1c3498d2d161a0d5451d4b0da83607923a6cd8319310a861c7838b070e49849ae866b0cd20cf427a82a124da3c9c418874d0d860794451d2a90d0e1a4c636474d87920f3c9ce92be85430e3c1c392610cd20a84451856b095653449d085550fba36ac8f1874c95e73e646ee82591f192bc67cc88d31fbd2bae4f689998d0a2782429c853234e0612150c5250ad612aca68838f070e4b7c4cc84410aaa214c0c287dd0ca6006c2c59275273e0a8405286090c46124a567c2db055d2b2e16d938c959340d4813823f1c352036255856d101a4ab42794ab583aa072c5464a8f98aa2a3c0878b84857715b42bd42b785760adc863495992b2336457181cb146929ce51b89e903a2262a537c97d14d72a540ea8ab0903713049a7881a85f74d3c17d48a389d24ab497f48939126228a532c6212a6d292e1cb920a9387194478a44df893a157c26f470783661c1a21fc43f2a7d095e1a38256936b00bc4e14947847e26d2446c0e9111902ae07480aa8fc31f844a345c98b22172250bc0cb2549207626b881c941f148c9764a07885a4ea24fcc08120052466016891893af0194a7242ed85d652720f9c1f305d9270e00d9478937f1f94a2b49b585823b1a4b8cd051a26156c687496d80aa46fa4b4c11f0246015c97e496783765032437c5470dfd19d6208886e838b071433a936c92c3046408a85489213160c2e984fb1211256e1d191ca92b325640e681d515492566a1989e692af15b4406867d03564e824aac10b1f2d250e1c991b68637198418d456f8ade4a52484c909233909862ef822504c1249e16e91b6923b100475f44ed894613b2489c5830b8124361f4939c92134d243b249018bc2089487d48fd894a1df492b48f9861e048a47bc10f098123d6087819891d316849b9881a8043008474a488d88ee4a8a09ec333027921e6063856f251d21260ff820117b520de07e82f085030aac1c382808d37132434d483389de03cca11416b826205aa412c0570992466c092481b85b60bea3fed4c1066d1f1e82e8feb029a39823d7c17303960e548e392d320c11e1e5928693167d1d4e16f913485a70e4c169474f89564b7a35dc04107a61aec04e4731840a1e3c38987a10b4109160d88389297d08de1228236878f046426483c68e4f06d40ec470782b22092374c4e902851b4e32782eb05d23e6a363c109021a2a62362cb6b0b36468c00e811e8c97160c32f864a8d3f0b6c34f429f8b16055c072939f00a20a7c05346c187c216ca35ec5d327e91a6e02b940907ed18ae31589c3068e2762315c35b069a2fb230dc01d005e04822e3c02f006634f458a83f68b8b0c3498b45a3906e168c085810f1369168e50781091771167e0878fee8b2711b42be84d70806549c28f457b874619f22b2c3950736324a267c473088911be2349318858f021c163446587a24b7222cc5f90e4e0dc2205c3cd0baa2bc422c40a9809e02a20b5c109068605ac9a8936e849f080c2f48a4a848b2124122824e846f21241278243046e396215ec203057a0bf2203c441250910161c086b6875b00bc00d8216852b0a542d043a9a5a2016494342998532440c86282391da90a6614c8e7104a642621ced095048e395a1ccc3d110350dde310867a864f0f442cf431787d61342169c26506e10af69b985a2855f080c9c6427182160434533416182c2042c0868a6e82c32b3c0848bbc8297052c56281091765052e085810d14c90096012814b0a2a146c6a240bb81763d3c79882851e85052e0128d6d004a143c6a3406980d228e450a84f71449016e74e805b02963dac0b08e02829705540a58de680d301a45798a0a80d31434503400980d2002212dc0e922ed094616d82052a2e09a44b1819505f508a625194f683cb043c9f484c083870f7c269416987c6133c32685aa82c714c426641578882182a053c0dd014d016e02d815702d2058a0bbc0f510f103c6374888d07320e6c4e640bb8176442414490ae81770a2c14390a0815718ec169400b88ba374c0554001801636ec4b080e9000100260f5891e80030004005800880033b8c779800f000202ec76f80691dd616dc0098ef481772564000c00b1b76000403482471dbd0006007800b1b760004123825304b63b7c76e8ee52472474c0f58465064a02ec48f8ee91dd64adc07888f68017038c779800b1dea) (ReplayFast.packedGroup 6 0x220c2f2948b0262523411f94f28e1f092c73542518f1a1e5c391870f0e360942696c4a522d120f624e883c9a4b34b46d885eb1a4934b62f085d71a45344e32786511a1b00142e54d0ba63e182a682c43122c5334e31487e88bbb0fa42ee4c93844a39ba63bc2250bc239ba639c5d722b931661188c558b1e07ac2d6475187420dda351d52b0d451b963a886e5032e06447804c2d817a01e2611c70f051d0fdea1083f6977302040438f0e8a87150c23c94a4974f1a2c6ca4b7796ee0b0c67d4b818cd614ba59ec2c305922dd2396d16509a10e6e1cd8c3a80d3445ca654025804a01a2371c4b90b250e7e0de839f06de1cb437181789623194c259c4b3096200d2542ca8514ee0d3c5544a85868e0d745424b0d8c9a2c3209cc1bb02712bfe67285e919f104e626d813895b70ca433d4a93a91a3b4a545c59904e6181a0e0ca8b037606d40e0901895172a2c0d981bd1fb12a2e7e68fc894bf3db41c146d1896604121cbc6d1072e2a4a525c5590aae343250ad1c50ccd27ee013893e93732cf44cb8b1115fe05ac527498b82c2262c08789b89293136c86f487581d2124a3dfc4d513e2347428189fa8f03484413142958586080414a445587a21154193464193e2289468585191ad9159e10182a10227175c089453da9de15ca153c2030bca1a7a150c3532805027e1c7944681230e3c3208091013e2c1432082a1013e0244153838b070e14f4635946f0ace042451c45679b0205cc90687110e321c8c379920b0762471a29ec6930121027e0488693013d07264be81c91515097e0c48b2883930b6c1aa9354813f0a841c783870716097c9ae8091054e0a0c04f8d7b15b6352408781df024628a40e58a5f24c2343a04fd35d013e31945468c53021e077c09189d30396498452f8c44813f027c563900913060d5450a851324c22ac204fc173013e21d450583551291027e0b984d50936043c1a988f529ba07243888719235e1c8c3798767259214f452592d5097e11a42288041013e159c3c086b081230a9c32082a1071e0e1c3df8c33198e2a7c66e817326ba32a4930809129ba1d361ab89e08123043c24d87110e3246bc379876725924b5425f843101220f24231874c96f3160c1018a998bae23a23dfc7bf05420e1c1c7864119a230c454e8b79054d1efe3208ba7170232cc61187bf19220a0c8bd838f17722a62611cba70c82339c5d38641170232cc12f8cef185a3244a2c81070bae097c3208cef0b060a0c8bd8c23054d30b63208ba7071e2e0454c828322f62ee6153881b13d52e9e5c08387071e4d741538c2d0c822a649308c8113b6206e0e6835710352a6654c8aa897030a9c320838f070e0a0c5c08ba715122ee49948a1497730d5c4bd4ba7821e46e43af8769235e1bd42bf917b021e46e43b486df24c230ac4e681cd06ae2d122bfc173238e15fc6b84b8189ea19a4287864113d52c3e0e6850f0ee9297e2f08f98854f0e3c1c582a708af297c5c9845714cd1c9647b872504ad297e5d381cd03aa297a153cbb905420e2c1c783870cd24d7427a8b0f0d262e0c53382a717912c3e52f8b0f17012e9e34989a8854f2ed43ba89b084531494114425f87160a9ca078641054e097c47588ef284e515c6d4425f8c820a9c1c38c4904be0e3c1508641054e2e9c3498d81147231541aa920c98931a4c6354ba78c820a9c12f810914e31a4c51c485f8d22354a153d41b174e217c12f82a7189229c4083810f02124f344ed4a7198b24d743358a71195131665618a15241a1c6437991c7039a4d744ed4c49854e097c5d3885f071e31243498c5506a6483262ac1730e221c6439186f31496471c4c781cb23ed312612f885f020e043c08493cd0d26282a5d3c387174e1a4c614c805114e1a44634945711452e9e619889711361a3c61d94570d0a30fa47cc69118d1217e1c5838710be2e0c3498b8090bf2b0c930838b10be21865d186931711217e12f82a10716217c5c9935d0cd213d44d481cd161d217e1c5838f04be0a9c42f92610d262f34a10935d054623e407d81df13622e9c0e58af290bf506c930886102e630a45c9885f26ba2e341e78fb90ab22e7ca2b914898534d742f581730d262ed424d83cf15024cac5cc843121fa30963488bd297d31a4c6874be78d2635e2153c25f05420e2c1c382a718622e446638b7996f20d5c4ef4b79a4c232144ef81cd10370424906935116890a9e930825f05420e2c1c38ac3054e206c08481cb0d26317c687920d00e21c64350941b02dd2d1628c8b4490370a843498a28854f1a4c5e4425f85420e3c12f8a9d0d262b6a12fc641071e0e2c1c38b7917ce2a345338ae724c22ac44c1835500e2097c56f9421273a4d7433481fd07922b1c27a82711035097e16d82030bd648249c6871715c61c0c131825f0592087c1538ae497cf0e1c1c5838f0c821a4c5bcca8914be2aa454f82db16f12ef63478aa696f3297c4bd835726aa2a669ae8a988c830e3ca2e868b0d1a2fa45f38bbd16f20a841c58cc702e617c4663942b0c8214744f046418cca51bc16d920d0f961c4432091af0e4614f47ce83728f971f2c9064be98d162fa43468c870542331c3df8ca909362f9c1c78a9f02e62ef45bc86651b52121464c8c25241a1c4438c91af0de61d9c9648f9103393096332838b28dd2fa656b8be90cca509c6d487d1137d)) (q (ReplayFast.packedGroup 6 0xe141ab48d9980627dc5598d15174a05ac68448b9870e0d5a315cbed1a922a521abc805112e18ac47493c311b2207c1ab48799fb6005a1abc8f710f230ac5c48c8b117232344ec82db0bae0d5c9c648f78c4a472c33583290b9921e647b89448c57225c8d888d911d220140e48b79094a0aec47e814312b6215c3158c8b17da51a4592822504023f82315c1c9100a2de415d895b11d2236447e89cf0c5621e447bc693167e345c4788d188c5720140e48b791a460aec0a1856f094a0e340ef88f710a615441e2862b1c4e194c1808b84939f050c6158c4517c62c744e78c4304020b0c0ea81311fa228447f14b79929e225c9ae81c8929f15ec1d18bee86f718841bd4459872a1162474c1c9100a225c1c788d90d3a0e2c4a788f716f21a4c68b89f511d22e8a5c2c6931a051a7633493ad0d3a26fa474c2030b06175c4744b799712322c5c28b789a93320c5c48c8702d627626a3c5730af5348e1d1837691ef23dc54a4b7b82e612745bd4d2185b21af268ec5df1a41346e219849d02e6417c2a0453d8a7a4eb25bdd3b526ad19062b6867c86f70dec320416b839a140c0b548e9821223a24d5c17321e50d261a98b7b069226aa681c9f51a0e30040e58fd699ff09a49654c89820a0c5c01a4c739c4e54f25d7c2db27352afe26884d3094614c254bcf6907e92396314827c9173080c5c447658b2e2afa0e4c1c911c91cb62c1829581320a520e4c80503921d9464488b9190e4dec3968b89071226fc54a8c8b021e080c2eb93050f2a1e5c3b3871b152d1d9644b941b0ec91c16100832105861e5c3828c728ecb20140e4872d07121a4c68a8905174626fca908d171a36340c2c18ba32a42343c67f849b0eca2ebc3c98c0107420ddc68c82030bae3e2a68dcd070932080c9b14d038ada2994255951e99ff2e8c687952123711cb61c281c8802f005c3964b11802e2c42259c01709652c3600b8b0c80d3005c034496d802e25b2504c0171411258600b8960878f005c1e346d3802e1b4a2e3c0170b8d152600b85489923005ca314623802e188a647c01723cd247e00b891e91f7005c47d4013802e004a470c01711c1321600b8e9698ff005c96b4c23802e543a4b7c01712dd302600b8ffc8ea7005c3a94be9802e525258ac0172921121e00b84869533005c6044695802e1a5253cc017162929a600b93989233005c48c4a4f802e48ea4cbc01723c524ee00b924a8f7b005c8b740c7802e031a01ac01700691e1e00b91648843005c8b3435592760d542104597821e042c4d5429f8b2e445a0e4c29f0392203456688968543175c916429f91ca201444b81c9071e253c46c82a10f7a0e3414f856d0cfa15ec9d0832b0cd50a7e00b87870d2622e46418c8d1712515c24c858504d20b6c645829f0cbe0e4c3db867b0f4651323dec0170392253c40288d905420e3c99c8a65071a101ca2b869318fe2e246418c8b1e6e0f4416d84990cbe160c3de42a1871e321c59f82a11a32005c48288f128ae345a150c017120a29941c694571a0e2e8c24c82a090f3005c99c848910f1101e310844103f6101a47ac6210cf1116613484588def0cac0a142fba54e153a0e4c8e505f61bdc4a788dd132e07243498ba311ea27d20e4ca6103922ac237bc2fb112e20144a793c30ded265e6438a95161e276247bc69315611bde4ad88dd0936236447b8c8b17da2a542c182dd0cc208942eb91ab22fa1bda47bc8f70d26345a47bc49b0b06293c0b9899705ba198491588f6949f29e416e866123d2095a430c1730e490bee402838d071e253c46c88dd002e21843c3820505f6515c31289b9a96e18f2150c2db1a2e0a8468342fb85b626e434989d90a1e0bea4dccd1713ea160c0868a98932f1a4c600464b93b21a4c4fa42a185421c6c325494f985625163498c44925f0a849b9832085f7126c08682fb14f524a632782e304f20882481c58726f123d61aa81cb11e923ae4758f8a900b201464786931a352016347880491e30c8410082c311d7308c3cb437b83f60dec98f48e599021a4c68048dd97d2321246ccc890d263452320d2850c820882463c8830639225e44b8c910d16321a45ac0170c420c7499c914e912f1a4c3468d1c9107005c8a7486b893229a242dc43307a244848be92fa900b1a4464347ed805e4bd21bdd4a50a864a3a14fcc2b1712322c8948c8282af005c1c4953b0b160a7c0ab83ed04ee0dec58847e59a0633fc69147dd964a265c4dc81cb149d1efe32987a1802e499235cc3d1190119062cb892e84df1efc320403f807e0a240f3809b0d7209ba39cc945027d0f4e1db83d287c308fc7f943199fda053473142d58bae461a062c26720b2390c11c9062817f20ac0cb87d480cf14d422240658f1e1c4c3d08928802f240ca7688eb0cd6201403288e5129e23c43f288dd00ce231c9f1868b11d61fb400b8361110604c411294f280cf0cf445a926129da23aa032c0650d1223aa032c7dd00ca23742ed8637017e0cf445a894f11e2155433c80c500ca18bc03388d907c21242033c06511ba160c2ce8555067a22d434488eb10d6231c4a788f10cf2183433e839300ce216c9fd89290f1a1e5c39c871b0b82482444193e7112d019e19e836111061fb409885c1044a0c62032c555067a22d434488eb10d6231c31b80bf00ce01949eb88d927c61fb400b836105aa) (q (ReplayFast.packedGroup 6 0x27f6284851b1a61269e4ce8685134d27d66a683cb1a6918761e683cf1a55090e4559401048618724f9c9f313fa15644fa4af19bc6500226ccaf102b23dca20ec89f083a13646f240bf817e034a6f7c6eb2802104c78580011bde064c7bf44ada65e12b401a4def9f26104c7ca440b8132102a469c8d31c2137b62c785b09bd30f642464de38dca08e430e426f9bc609ba6f3c4cb0f861e1a6f1c9f11bc537166e285b90b7644c26e2d0df0b6e43a23a1c7431cce16dc73847498e9218263038609011e1e8268fd0891d9e0534805470f8e1e4fe472a823f21551c3e86a870f2125343e02b8d0e8e8716e43a14a4b820e0c046e249718d1e2d9a3eec7dd12e2292c68f4de5883a3fc26f1cde30a3213fc5124de39472141c6b64ddb87d212326ecc269169d240e98184990cc60b744814dd7a26243a42dd913a9ba708bc19b4dcf8e02098a2e8c10b0ba2160c22a4dbb98fe2c549d54d298aba1f0c1f4909f17f6014400b9539014d0d462528351077a1542692c6550cae32f2670d2f31b9e4bc2627cc9907a232a2620d52314751436670850c970b34a415d4b558c8a12fa4e0c55d07d254e410780168d730f3435c45059882141462748d787d24bc21a8c4a529421b82057c35116aa02bc28d868d19b20d461a889c1015e0d4428d88118d1a2fd228ac38918a50d461a888b28893260c280898086a302bc28a86651f761a34057851b0a3a14241a884f50cca235c65c8c87094649fc64c94271b5220444df951d198e335c224843306d2215c5c24ce18a2a146c654450d93b614344f04b558d1a279a057c0af203d2cce1018b1293831a344e040af815e36ea421c2f50c86199a381c1cd165d19660e58aa68b830b0c5aa4261858a2caa057ca0d0d1a02bc2ef8260868b0b7418f4261869e22cc32c86670f921e7c38186650d16235c6438071284e26fc66b85870b82098430682c10c7902be34683450cca0da46928dd307160d3c2ef80af108622cc1a7866506d2077c83881cd11ae32a40858fb1284e186c4df823119c1210e3458a9e815f370ca548485042204440578eb11eaa210c5994dd587ba2fa26e9cd250bbe374a37fc6ff004d1b1e99486c713b5374e332834f281e196433387c50e2651744da88b29a4b0e343468d249b8f046408a8c7e9a4b0e3c1c485df0cb20d2c33387c50e261994345940f165e527c6194b85844a438257ec22520b90d1656b868d068a19642ef834f0cce1f143c78f8b0d160804597434587160d12509c20304022bf21a2c5df0cb20d2c33387c50e261994a078ad704060d124c5cb85024105864c5816114251d962cb876514c125d69e783828ce719cc4ba4c8d8a6244da53bd2e50f8632342ae497792ee29da553caa703aa2b9253fca7f286e401466a48738ca2371a2f8c5f11a49137e32d84de8b8f00ac2e3447983d621ca1e1c479078529e668d8a78936b0d0c9b84031806226d268dc58d1a352ee60418bb8878f129c9e04359898a0f1a163c063058d093e1ac824e8b8f00742e34873803a21ca56fd53b127529fe550898503aa2b7a4bbca7f03aa25da4bac97514cd37268a08ead082644fa58ec65106023722094cab3088e04a458e4dd18ca60f0426394da9b9f0f7c2984dcd8ca237269e08dc785c6251418b8be89b8b51843294d65a8ca35924fbc68913ed370e1f185b2943b009c2a748a9801e2382448c8911151174e2e98a1c9b7f3f742d5461d9eee428c30e9010938b0d741a78bfe9327264c4e241c588e207126decc5b0a12274a6ddc68d2a6536c61e88ca29ae302646b84d838d16366a6bccab325e535c608580009ad71a043458c1e9a93162400785ab0b9608ac5374bed8b522fb25e2c6570caa2f1268ec6570caa1a3465e4d1b87b616aa68cc7d924e6345631684449a1f51dc090433581fe0cd22efca0d001e50b44df868d0d16177c66b4d09825e5172537c3dd14dd340e1f485aa99231e1c2654c8d8b1a163c4a24c4381d20b42537c58907de29ba5d9d4d517650a061fd85b325a20a02602c58b2901300e0078a6918fe16aa5f7cabb039607445194bed8986194a5f1ce1f004d2efe00785b30b5a0fbc63f415f8c9e057a5d3c00f18fe247c2d54ba581f6487c2d947bd8f7a16343a9415f82be16b25c4c4890902031a5c2d1a328ed2de62fb860d0cf52cfe00788c78c42231a592c033003e085a58ec6e108f22aca362c6c527d92bfe266842709a117c62f485f11a3907ee0fd860895671294a9e80f50aa12a56252865294df1e1c6424a518906122c0634a37a75a509a48cc01f1231251608e89449447444c2664a11942235bc28d8a2694231404a2d48f7894a23da4fbc68d15fd276607a818a939f273c6b58509146d273e28d8501144526ae4d5920c928b045c01a48fd8456172a47bc77d240123a63448ba691b303cc19b42ed85da451a256c4ad192122e607a81208acb15940e48a50909f05c40b986e11a1d110e22186048fbb25c42ac855f1a0d159634081c924250d5e1ab8bed06ae15946154357977e0e544278c0486930b741348d1a84ff014410c41f983f209fa0e4c897100a07241ab83490742472c1bb935d05ce0e84a1784a52892468c09f94c1067518ae9ec833a8693225c0e4935d11720d5c44b88e9042a2fc427a8143071223643ee862b03be0d8c1a4820120a629bc0e88d0291d3) (ReplayFast.packedGroup 6 0x367c2008d6c920702bc66e8bfd19de330c61e8cb3120633d22bfc0af139202bca828b050afe51143498099183a367c11282331e6915fe05788ac8887053c1b4801703be36a4221857f156e51ec45686f5080e0c3c57d82011b92414a37ac8ad03be49e4a829445117a254c582888501323c7a2bfc017029e047408b8dd5015d110e7b0811d022e090e63f8a94829f36a41218a85048636a400b8107029e2764057848509f22e2c7dd91b90ebe1da48d786f508863374554857f187927662c582210c3609e20a7cda9029e005a121cda9002e053c1878a770da21214121414f93b2041ca828d2f015e053a0b1c16315a130462ef86670f8a1e3c10083211f16360a605c48b14ea10ba5a9cd650402266e5a9851b0a02266a5a9c99d0a122d4a5b8d0591fce053472c4a858da22a12396cc75152231343968c3c8f9b08043e68e0a962f4be49ab47cd86421f3257dc0af10c222b2542c0af1f7622bc22185bf8b7e2ce24bbc12f288d25567dd88ad115e21842dfcbfd19de330c61e82dd0cc2160c2df832090c31a4c63588611b49243e074848e8efb18842b287d88e4b30746cf872518d5159699194bb04f1110e0578442875b23ac6244243815e1594119824317fa33bc3a48cc28487090c58283ad0efa1a4c430cd9f11e2365a3becc7517d631743a4c40112011b4657c831c869334bc0578349121e1a4c4554443960a31243498d81183a21846cf43ad98f2309c6c688611b6d090e58b8b711642296c4308b5e82c7352c6088d5d10c2315a00bc24302c60da418881fd1b52077c00b83ad164a110c057947b156e1b44670852f004a2552368c0af18161294979953d0a62120c2234443875a077c0888621080e2af40c284430efa14bc0128977025e2a12221c3ad0e91005e18881df0412084400b852f004a2beca51862111ea110c0a1800d0da125de0ef8f5321c63ebc837819712ee089455d4243811600ac00c8089017a4a4c11881db22fe0da40a482430fb527f62eb8db6915722ac5b347999aca1a2c5bd8f8b0f1a1e644fe89d3133a28049ab8a2893fb27f42848b5318b64d5c6b14b7b9ad2142451a48ab9ada31ac6c08da515ce2dec69c416386d20c440ef81630a5e00946d488ab15f702bca3d89559f5e255461048ab9be634ba0b1c3691b5222d4057947b002e0eb40c58163090a14c413785f1226d058e05781df157a0d244558b04802f082410880170f0e0f8c0b14aa19aaa0f4469c4a7d894a33847b08b4d12891fce66389e1153e32a466a8a7d0fe51dd653f89e319922a8461a87751955056e663815b19512b76348865914e529c65c58add28250b8e1718dcd0462384a524ccf915f635dc52481cb18f5234e5208e0511a5291e67a8af718f236346af94e3148d2556012852f14e21d6c44289551609308655489eb021632ca605c0251a311f963f284f9184222ba3f2cc0b0fc92b96348869315c9244648886910d26365268cce0d1843382c3ca8fbb0ece4674a974bbd977a2a7a559d1911a8d244666a868f19c9243e69f8c7115de30846cb8d8716de026448847e382522d2455947af92d621044588855121e1f8c49c414f86921ebc0a78a709a2b34641de92728c13182468a860a8fd735cc52088d309fa356a3f3c7e70fb63c843f54e17839214cc20e44af895e469a6b8cd7113d5384e94983a3108222c479088949c1f1ba42bd4e0da88a0f447dd4e0b8b4a4c742c18db692a7077c59c8aa917fa32846618dc90132254a0a7c14f03be2c1444280991dfe2e2c349817318d537060008dc1028e3be21a4cb3915522ff46508cc3187a33441a48cf49c131bac20c94009ae32ce45548ca11ae232ca703d51b19dd38166ad850f1b2d338e6cb8da51aaa338c91647af96722c844d28b1714b61ebc5af45d18d222aa44f58cef194217446594445803e00743168279088a182a701c4af09d6087433e4e01a0fe3e3471981471fa937fe5fd804f014d37e60a68f649bcb047408b8de49bef1a34345866528ba504c6198b2f207e331a286c68d0a19313e297842e92131994345868d1f7622bc65c8c4f1212335a3d0c42f083a0722311c6230c0d00b6016952529a5110e304808d0f42110c01a4df38c4212042b986789923045c08e8035078232426f2cde30b3600d432984c729a529560ea8a549bc70f645a480a708c537567b08dd48c5318a41d1867a86f71884532837a9a5f18841bdc37b0cf106660e5819894ab072c52a488583aa072c57340159a5e0054442461f8c3e4f2a0b2c1651b9207545734dd98baa13626eac7a1152937264f581651551234e5208d5b1b0e31c457794e319cd054e0a9898c89b313644698df49b1f3ab483a81591f6d1b263ee86c89ac337246b08ea3083244f26b0c41f08223a9269ac68719ad1b267da9073208e1b247554c91823a3242699c3ef1ba934c633680248b73357c6ec8c568b6f16e42db90ea9a5f31b466f8395183d24460b989109817302c6ad83cb079e34fa605c3cd079e34ba560c85504d222c251cc9ed0d2628ea0b2c1cd039633720a9ca3903a227aa0a7cac1189a302c69987af19410086010815302ca053c70241539fb2054c71b49e597de2792516ca47131a289451689d5148228145bd89a4901f203c48d894d09ee24c263dcd6114922bec6c7877518f532be657854c9a5729146ae850f1b3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e1c2804b061e36a402581630c3612c411784c787160a82258c04b002e0b7c990830b066d11964cb831c87f3538c52d4349989a10cc630430380ae16ca0b1c0171b52012c16f8117023a058c1c5830b1bc6451c18193ad14fa0fe2181c22f045700ac5c441638096047408b80171b520b7c0b187e306924eb448c8303045621ca1a4c04b002e0b7c6d481630fc60c0c11781f5098a131c6f683f9252a4ebc07187a08607005c16f804b022e0c2c8a341c38f5e31fa0b1c11d022e37541c58d2e80eb162c68780e480970e141c5804b1b521fd40b18da900ea1214244807c80eb012c3268da90bda070c39c8771044201d401281df1be222cc4f588611349070e2f6804b02c601d40ef84a509a6070c0c4921f04de17c48448fc3209a3b3c0c8815910ed058e0b18da90fea012a150c625137226fa0b1c38b00ea012c32687710bda0d2415084b11b520884484816303fa216437a87e482c717b41a48025009619343b880751b52088448481df092e0c0c0b1883b1ae2119452089a513aa23c45224465910a1d6c7cb905702161df2181c02512120c0c3498ce719ea308423242a1869217b4025864d092e1dc46d48221121200943f58a47088a0a842df85d7245a3eea1a4c5ed002e01d4025864d0ee20b7c25284a91b52088437281fd157a4744176833d06921bf451688af1156140ca9446fd8bbe1e621a4c18b03be04bc1a494468dcb012c32687711b52088425284a9031617b40ef807509a64e5c37e86090e4a28b445788ab0402140c3728ad88e4b2d4c37282e28dfb01d400b84d3272e4b9c19e85ed009619343b88da904421294254818b03be04bc37e85df288d1bf686083490ef91bd6903842e8c13266c5ab45ed8096193400b82df0b5a474418482ec8ba319342d64305aa760c1203ac0750a6212146d440758716012c29784a50ee2193425484a700ea36a429887af14a111165a38d411a8632844788c4c86931dbc3468ad71a4a304203ac607088a1822025c38b002e1f3442d804b05be2d3403a821700b2174203ac01705be012c5a686530b22216c03a84cd0f9a1dc41c585ed06924eb41fc94d117110d2601282cf113e1bf479786f50bbe2dd45b9834916dd17b600b82df12ca2252025c85b00ea1f342f691890716085c18b804b00b21c922f6c07510b61f341c584cd29820094429875d0bda12142f886f490a7005c16f86530f9a0e2c42d84cd298200942f686d12346077c44f82cd10a604fc06d8df1025e26244b9898512f6261c4788978913f009438745ed8bda0b3c37ad0c1223a08d487f45d185be2d3444f821680eb01d46d493ad07f253444df43f9981e15cc06188e080eb216c3e6807523120fe41c588d687f3216c2664075802e0b7c32987cd10b613342e883f911ea166c00f86f500ea313a47ac5d1002e0b7c32987cd10b613341fc8da9003a1bd4217848b22fd1bd603d86f487f30f041fc801d0b35174600b87cd10b64b9c1c584cd1b5200940ef87710ba253441bb92850ade23d437b883b0a8e0c7409789351be221da475c68d12f5174669785d091af2c9410b8859113f012c3d0485b90b614ba2e8ca0d149217443f54895802e2b6c9734873a31615ca435c33b244219f242dcaff0a611f3600b82df0ca634dc2c7822f002e0b7c32987cd10b616a41088075085e107444b485b8b6601dc1c58af902f51f3600b82df0716194c2c5852f0a62110c1f192f11b52122c47087af8fa21eba3b8c38b070a1dc413e477d94b608045774017870a005a27bcb3d19f22cf427b4725885e1c923b8c6d11b511c9607d86f5839213e4295889e88cb32842328cb28c5b328467a843319a110fe8c4929c860b18b406343039aaa365c6d28d6d154221aa15dc663087d058e4fe8db2829f2c5c3e64021989a31d462b8c6118e2053c63c4017871a005c15d8da912b6008439280af02c6077c18186f5015e51ec1b4818906091bd6a3d8369187a275454886f503a2042c118861b1f1d1c966918da8804336a400b8021101a1c92010c019017a4a4c99c813522fe02bc1b483a311de22c444a8819072a0082392cda9137e1c921d6ccdd1b4a080416183ac8e5b4c041904725802e128c42b8da903120da40ef8d23015e51ec18183050deb30f463a8beb1522074457e4305a88e077c182901702e62df22dfcd8b148a357457a8b0f1b3d13de1628b3885cb0b946de4349869225c2224c64f1619005e00b895b1b510d262f28201058a23ac1a442a198ea317463c8c7118d6315c626849909ee0a82171c4490a360b8a0b1c163196514266328c5b13a60894a754303860631aa00bc38b002d10fe3b884e086931a3c635430583a23722181ccdd1b022b9c0b987248603312461e42e58a3614044e842e38a122b520a7c5d710b5005e18180170ca20b940a780af05c610fca68887312a90b8e00b830305ca053c6d480af150a2acc18282e285cb0c0c00b814f015e36a41a4856f12aa02bc17286512a7a389c180947b0de90d266d48303069115fe10088eb0e590c0e00b83031edd110e46b8d28829f005c4948da8802f053c221857f1b521df42df8017080e2bea00bc4430afe005c1b4814f1b521df448185bf99ce16fc659490393921bd23bec0af080e24222bfc44306d2005c0838da90efa02bc481857f090a272429584f9120602bc8968693112e) (ReplayFast.packedGroup 6 0x26439882050f8a1e2c11586ef09ea1eac0ce44c7869e0e8433283771b5112c6169834f285a0e842ef80e50cca1a34345943f0aaa28348e583771f76504c48491210ada331a169c68d28220b4c2ef868b203e2b3c61942d38d1a0b4a22fc59119090b4e2f986650d161a243f0940f040650b422f82db24121af4388872309360b4c676449b937e335a22fc68b18650d3e332845f06960d3c00b8d6a88bf17a4332845f05e6080c1b290b088bf1994a1684458042503a1aac10d06a910fe2eb891287870fa46f343ad86822cca19fc33f16650e7632683c286bf0f1c6444359822a0d62188c3850311071615f81c48297063c0a54075803201d214fcb7b0a02146c510424384062c1a0fac2030d7904be30e89f48253141427d851081cb508409480e5071e16cc3328da9025e52ec1178a51296e10a40bd41f187ba0fbc7b08b150062090a097c0e5071e0394188812f0b621f44180412f83e20c4409784f513e2530c14f412f8cca07d41b583ef07ba07c42ef87d1162a3234251812f069304ec3fe431181ca0e240fa85df0cca145c332868b0d1a503c3b78cd7186607fc32a8a148457347433340e581ca04a60fa90ba81cb0394188822b1b8627c2072c0e5062250b411581f103ea177c3328dc3069214c425292f302524bf4511830f023d09de1b5913684e7303c60440e583e250b411586652a7603942c583ef07ba2c543298a950f0e345413b82731a5e36a2188c311045619946e188b30a3a225a188c6651b5207c4115942d062207d42ef831d06930d241aec68b24490d26332868b0d1a22cca09940f28ba335c66381090caa161c21987cb0cce30cc3e283a10f4a2de218ec80d0ada27ea188d53b01ca301412f430f83060d42181c61312b108ae0fa866528ce07d42ef850d0cca503ca2e822b1f750c063268dc709a10a7e25194cd04bf0fbc1ee8dba825335e497992fd077a04a2125cf9f1f5a092c6fa422b821e4d4c9e38666844318843ec421796d604a2097c3ef07ba04bc6dd41f78cca00841ae835e83eb19940b141f1a5a202ba0e1c39d04a608ec73641638042509a0adc369062100861c68020829f5474063412fa96e01d208ecd731b0e36cc87b8d3e80eb02f406193af00e9045e5f692f080430e1401084c71b5101d68bf817a80971f4499e402180ea47441c58017022e01d402582df023a36a4a8e93af045e02f40fb861b03ea52d497383290cfa13945c48020823b01d42e894c0822f01d4025801705be4eac0fb822e80eb04bc187812f022e01d46d4811d13160064024805714a2385a08ec117025e005c02582df06160cdc09d83030241045e1c5811700ea36a4097801705be04741158de4823b005c16f830b0096128c9d5814f099604741e0802b0b35047608e82df192200cc52883f4829f148c9d48236822f005c0258075101a04bc08e811705be4eac53b81c280eb005c0258da92a3a04bc08382df053e4ce459f862114ca031c33c855502c6186c03a831d059609e49428221086216040a788810a1a234c69582170641053e0ad88d3069208040a7415b8d1a1a2c0ad416385be4eac2cc8944829f053c59c412f8716058c00b804b05be36a409781fd101a07c4592825f087e125c22288d30602117c44083ad1f761a4c28789ea88bf291c7c587951f761d9c25e8c210d260eb40a744458bbe1434222437ba8fe380c19d425f8096097c1bd41f18096005c406812f02c608440f880bd296e076c8bf845f103222c448d884112722c3c4a6445f811202fc9a044458d1a1dd434594130b0a1fca1a4c5a1042f3eec5c5878d09361a920a7c21716bd04be0258da902c620340c4812f029e00841a4827d088a12142f844459bee234c22284850a2d111624281c9221e29c42dc434982c636a4025880d025e053c010825fa6722e22010c04b06f609f412f85df11a61114010425f9cea097c440850d11a60eb441d86931ae1097e12f88d3148e0d244d289eb058615fa0a7cda902c6053c2428532829f13d40b1812f009620346d4837b029e177c4698301860211162eb85be829f097c4698a470602111467186931672053c668425f8d162b5ca09868d165e161410087f2825f012c00b8da9101a062497381630962077c12f86c10a2e140c1bb862101ca4b84195921f08be37c409784d31319140e00b804b101a547416f938f0a06118c2448077059a1c3a281d1f1243a1c3a269c6c106ee188407292e10656487c22f8df1025e23aa12fc017009612c40ef880d0312058ca5d84d3001e177c2d985ad272e097c534851712ed134e00b804b101a36a41bd8e3f02c61594258850309a622f41a4ca4703be05947cb9065210a16e41a4810b04d2296a281c5652976145c44085ad107602ec12f85b3296e29a2269c04b002e2034258818925ce134c19581df283e16c49cb8d0889a7012c6d4867b101a0dec258868d09a61fc460444d38cf6038c31d870e8963058c29983f9884e16ca10bcb21169e0fe44d241f18f7a097c3a941638716012c251880d002e0b7c9d5816303122ca425881f109a6085c592843f062e0dea269d51d002e4bbc50787bd017a123a258c01709460b7c97392e910d60cac27986771da1058e02584a3002e0b7c9d5816303e212c410b831700b24bac291848c8963012c9778a0f0919058e167804b09465164268921f02f5)) (q (ReplayFast.packedGroup 6 0x21ce01b803d1be921ae0668dea90c30ee4228846f28aa027242dc475018d2166326864f0209214e26494bc803b007494848418a6a15d241bc123224615dc7d7482f905e2f741018b08906314c4490852e905f2f745b74819a46a18ba406c66b00411ff664186931a0d1fd613493b32419024e161809287ef4f0c3fa43ed8b12346c48685ab07da172c49983f6812707fc04947f580ea19aa387c70f19ca0b1459847e7a186395c12c90ac8f9b0064616462388021f8a23dc20f040e00d2104c3910a760e0a0f6cba9250e11cc98a87e704124a1c9688059011e162c369848b162207b431141ef83de20da104c7e717524a1c213866925a211ec23993150b1610a402c808f041212cc3e6854c8fe34c9431e4209a5a207ac0f682090fb218ec1b382548fcf2ea494384730b164b4498a882f094a11ec3e686e08fc71f8c3f38ec30482399a3f3c259047e43ea3f1d11b1d16091c86947cd8ca6462408088fa88f71f3423d8003284d1f360478a508f7b44543de8259048e43423dece870482398a23dc47b24b6188456f863c88f74f942238e1f08f619fa3d7c38b235910dea608437064a344a3a4c063010e119c8f746cd8d460754364ca13172a07fc59846839ece19a232ccabb17de073466b4617954e073432c8cda8a0b141433785b518820e2c150868f0b831a4c4f44505804219a41c582a11ece14122bdcb370d262d92282c38b059e00841c683850cd2077c70784d91c0209641268e2d1bf605146ef44fb86c24b9a0aac1d50d4505460a881551c8502ae0558411083e38ea258ccd70d0a33c2236c1ed071209e2210c0511cfd0046366873b09ba11b400886ca86d30da44ca82c90586268a1b4c2c5058627a21abcd6f0d0e32e2188cae9143501d61c6807483170f3c75c40758612170403a87bd1ece062c2d993d5098600120c5c7bd0b820c2c03a8d130316130c3298595045a1734446817a83170e2c0ef838505e64bc426883110952062c210801d014e37bc4a783a50e910986341898e842308441308cc083b741a47fa814d1d0d02ae83c84191c7101d605581db28e60c3403a838f296d076e0558385074600a40a0801900f600ac118800f017a076c18584d90fcd02ae18480aa8623077c0e4835706221f741d285750c964ac48008fb5028a41ca188c1c906ae0e9436440ab871a25743de87e306d21ebc05585c106160e143f892c70986215c27d8b1d08b6122447081430962215c2828311020914162ba8385074a061430b44fba58e3f6c0a0818509f6207c28287eb0af513ee1d284fb0aea185e3e683a503be136470483970c2d1fc618587bd0fc61ebc05584d1046612a40a087f102f61fce31d88828fe30e140ef83a51ac203c44488dd911251fb65a48dca8f9b03c451787cc8fd7303ca4747e58a5a1072364c1df0aea1b223d7c3090f5e487c1c582cf046605ea3f1c0ab0fc3072441847af8b821ebc29647cd8386450a3d7c30b25e20e144a78daa81570e34055473f8e7e1f4a055c7af0156170491787cd0a59185e038861709b11f3669983dd07de0fa42618bed0ca64b441c28c7f1b96050ca5c92a702091f2e39f93be8f7b14b42e047af861216ca3a4c3971ac11706334836881570da411980ab0cd1084616485c081571ebc055830d0b6502ae3d78ba5028616cc10682110a5a0e342ee81df014e123461180ab0f7a1f5405f899312fa261c3a489808f7b077c3d547af974a14b41c58d3307d22fb42468c23015605ea3d5ce0109b2034c4158259048205146fe47a594d61e860e681cb190d1e6602e80631d311e2e44688828f0f2dac08f8b1511b11df623b86788eeb11dc319477185d6469a3aecb3124622d823adc3e90b651d4e86f846d21c91d36560896a8e4b4f0c010470f858646f237ec3e3060216aa1a4c64d0b1a0d2237ac3fb006a083c53c4349962a0d2401a46e58c9a43e43c34335866a194a368d39d28424f5402c89328d832c545f6428985124412352c1cb15a9195612284d08c3b08bc3f694c087b70f6c1f68b148be301e411b45ed9586058c2dc45e985b620f22e8c3f1217116fe391860d270a49aa2dccac328cd16c63488ca88b431a1466242438402090a2cdc20304022c022bfd3eb270d142e28c850b13b50d6e2bf835b06a626c22bfc74d1725159634781608a3b080410189908a370bac8a843c796d60f1a176c64d0ca20bb2288c6911725094610282508a1b01440534505894a15bc63945038ea234ba27dc4a5195d134e1d0893c898f023443f44bf897e0e3c00b44bf941a02bc33286d1284d12be213913688cb50c48e6434b975e26b213ac96d006700cc9fb401786961a0413a8665002e27121a5c34b04eb199413a8017284d10f68a085bd21e109d613a8a0c84cb0994a854275895e02bc25f942d2672131c13a9285087a1192263c0af1a4650b225fc0af285a4ce44df876f0cca503c346868b040a2fd46908cd6896352e449f44af8cca058c257425184a23e2a257c68d069602bc2f981f703fa1994a08868b0fc250b45fa8da905b2126e35e849a83ef03940fb8ad685a702441c841f78d020b4c33281f728cd0d3e1e884be85a70d743328163069e177c072866505a60b9ca1683a109621a34345943f0cf611f4263940f1b5251748e584d30ae62d0c25781871149134e2528a950ada0e1c1e28b2f02e2) (ReplayFast.packedGroup 6 0x4eec82e8741033e46340c2405f942e032c90a403fa1ce00ec23988850922017c79a8049031e073c86e80d9081a00dc86f83b7007e438c5038e61142e1f0435382830e764c1c874863b219e0a2c143908f08da431a01fc1cf01b200ec239888509ea10bc33687a9007e50d4277403f807e009202fc1af009300ec442804908ba02a2024c8850092017a090ccbd0bae32ea024cf35009203642068037142e1a9c873873b00d6073c86e8255024218ec874867521bd048607a902901b2103401b8a170d521acc06581cf21ba010401d8473110a1244227809d0326077482e404980d600fc090403b807e221402480f30f5200ec090c179024100ee0e790dd110a01243d48e610076438406c840d006e063c0ae8f35142e032c228921482bb01240ae90e301e6488487290e121be119c87388850f5239840e790dd006e06a40d1905d2052153c0688537256e37142ed82550c7628aa0aec88500921ea40e784f5085e0362024cfeb21c205748718275009205e602a823682bb03642068037140e398486f817902ba205c79a874104aa08dc8c681e3054905e601f817884eb09d426a84f5007e34c213acfeb21c2073c86e80d9081a00dc86f88170e7a1d04359918d12ce40a413a818f033e068c82e8f35008203343d94275806e036420690df102e1d048c68967205200fc45c41cf81b2103401b84270852438c73090df039e3fac26d809b21c2057440b8f350e824b1c8c681e3834606120e7c03f01e6015c090803f01e6015c803417989aa2e0206cc66b01b105de01b922321cd036606c803f0a650366871803f0cda145a02fca751cc100fe01b8885007e017c86e809b01b21234247948f08ee439449f8177140e4e540bc86790fb905e6a8e89f282ef439486f90e3081e135c27687fc81b300dc01f809b21c2017c0bc92fd124a03640bb90e309960bb488c89491fd505de4ff8a1881b3438c06c866d006e22148739287116a1724248817708ea43940e3c4d721bd05e602f90dd013600fc50385291cc2439c129908f21c200dc2ef8a0508a2108479a40d9806e15d451790e480bf439c02f8473001e2214063405f807e221486f90e1077605e487384291cc2103426490e3096e00dc2ef80d9092211d423b90e521d2135c02f95270a41036606c863b04a905e601f88850992123c23b80d9a1ce19b42e68dc50bbe381a01fd0df01b2438c25b8037007e41740e390dd09964bf420783b70946164c0bc90e508fe15ca0e3c03f20ba036487184b7006e11841ef845b07d23cd487083bb00ee398420b81c70392164c26a94b921c9071e20b815c830b259c814415da48e285a06cc44f096e00dc50384c91cc2437401d815d21be4e541e987330d5e285c06c8f3482bb43745038e6120ba4e440ae4179a1be103c3fe84d7230643920bbca1f0ba628920aec0d1007600dc03990df0d521cdc1e9413d957e14ca01bc037024b417401fc88503c500de44280371cc200fc7f5814514ea3e8a01fc0371cc200fc7d1815d00fb438c216888500f900fe01b8e61110a1ea201bc12500d6071c0b390e3112200fc0ac8fa30f8e03cc442813f09ce524c01b8f350112013c63f813d071a475c29182750be104f60ac8fa3038e01ac3e3816721c622440928883006e3cd4027808901e604fc273854d0f0e0484264852302ee4e543d0403781e604fc81490e501a2064c01b838d027900de01b80f3110a214c86e8861191e438209ec4e701e601ac442854d027a05dc090805501220b3460b4177a1ca13242918b97272a0084557413da1be03cc42982b1023e048c86e8055096e148c5cb83b70d762ae422781f6824b01ac0e3816721c622443a9803f21ca06e40ac8fa30f8e03cc068805d110a022c7a0813d09aa05dc79a8081024a063c0e693d9264e14d48638563057249dc87441778116068c0bb80c70ad602a2092cf4109aa437c07980370136438409288530562437440b845127fd04961c683850309026e4428c8e807f01ac0e3816721c622440ac8fa30f8e03cc44283331e6a0494189832f05ce0ba416f885321ba0ac486f8753007e40a40c68f41191e4aba01fc03721ca06e4068819310c24384047817121b600dc872805d007e026c86382b702f1026e0408279039e0a0c874809b057e47ca158c0f310a64e4a092c06b038e220a01fd02921b6439415890dd00ae1324092830705c22fa484783b5077a00fc20190e1218e1cf429b89c30e9617cc21c42b1a052436c01b808121ca0174442886124fa438439e91ed0d6624b48f7809b218e0ac415f8283219e43a443482d0866701ac0e3816721c6224487281b902b23e8c068805d066505e61b780830e5e0dbc0418179073e1b9c2b04333809e022432788910f8e03cc4418739065e0b9c17482df0666135486d93bd023e04941da90df0ea640a4264835901064e5420191ed125a47bc86382bf039e43a207ec0fd027d224682e88911cc1225673090df0832439a448c7c702b213a444843818702431a448d3211f4522160718e6101d2251c8674883a0ba39843e3815924363e8a440cc550459206650581d112fd00d625994710069196614c881902f518ce7cf8df504723e9a30bc61714e518be32c89e486672c5419943058c660c14317487f8b4a21de3b38b548ecb116c24645978eca29842cb8ba08ecb1d94556810913dd))) (q (q (ReplayFast.packedGroup 6 0x3d8401641379a060fa43e18300823f0334067906a809f013c07a81a3023d04be1d082e714bd049634289b081e726a434989b081c31a4c04e40b58eb2115412987f6816719342d484d0813b3eec03e80b51952217c0708d4f019635340598b4b07f632a448b822f24da02746118ba50c4e265c07940cb8196080c2ce8d010bd632a43488d5324da02cc5a58fbb0cd214b46808917171254741f8812f132e049485c407d922e16c46a980d900fa35346548c0d01662d2c09b871f0e260cfc0ad4137995204dc606415b87162ed209bc0b31696353c12b838718a501f609b807d01c316c40708d52826f30346548347284252ac119801106c63eec33485b319520e3450591d5158e077c0e5826720c503866548917137e0382092cca9024a245c06c885e824b032c0928a0b1a9e340407d85e100e247447374125819649b407d8ca9043e353c079ca0b1a0201c42f08fbb122e19a4749852d0592354ca8e8b890fa60ecc41540e18d0e355a065c5b1019501f66548c0d068e0444a5580111a9e02cc5a58363041a082c6a685d701c23eec930807c81c3353c6a685d71416340403d80711cdd03664df926c819702746a940b39952221c94d885f016630340658c5305ba245c40f89bf184635446a7860d0b0e1162065c6911aa602cc6068283122e0b0c065929b137e08cc1c494ab21b22b1c8d690630396282a065c6911aa64a6c48b809d137e34042f08d4e8167217c0598d51110e1a1c40f8d5681673eec05985ed012602d69e18bb48167217c28a8c53058649b45638a0b0396077c48b809d070a0e8433d8d01176a048c604807102121e140708ddc813b245c528409b937e08ca03eca0b1a8a3034039c1310093050c7f9403b80761a240244063933e07fc4d94049807623a41b594670092090c10a90b0809327dc01dc2cf09ee08544179467220d00e6a338cdd1b4a2d9c635809317a9008e01c8a5100c601240118255007200ec1fd8c0701d24a0a01dc0390092146c9ea803b00e6083c1a48a0880e7012401182cf04a9018e02480390da60cda01cc02300924f542f680630022095401c953b00924f549594063811e003ca9d808d12be095495987f8809300ec01184d5081a07ac02485b50a720c4c2f6879900c6022c0468089011e003c7aa8ea1221644cc897904501964b34233874123da46349e28fff066244940de892c80c701242c4803b03d614e4a408a69273901268e8803b80764984a13403b8b5a163ca10802324c20084117803a80833214002403fa98205ea01dc36b046d008e90392610b6616b4a1083e708561934327941f004631fca6780f302b6215c1b3917f01c208f2011d2070052008a01bce07111200da01cc87d1bad00de80d9124804716cc2d683e7026e02f463f401180220492009c47d279100460d481b90136438401d8fa3006e008c86e8045002200e4009840d085a398486f80d100e61aac3a440138046437404d90e100763e8c0098f3508a22004359803f21bd004e01c802321be004c3da93948027004401d8fa30046437402281a90372026c8708037036a1d248f686ab00e6205c0098e60807f004404d90e1035211a40dc808700c606d435f4039a1c600e43b9803b1f4606a401190dd097215f401b81c70082147a01cc02321ba06a439d815c802300e40088e6121be004e0d484d700f90046059803b1f46008c86e8045013643840d48469006e00fc20680730d4e437c95b80111fd6027487390cf001e004c6e2403f804643749c8802321ba06a486f803700763e8c02280b300e61a9c04d90e108d2221495b80110b6a3fac04e90cf016a11dc31d8775060a072201cc0b300763e8c01190dd008a026c87080370072398486f939501b100e604d90e1004643741dc81a900763e8c01b8039081a10b486f86e321c500e601f8feb0352155404d803b1f46012407580ef205200e40c692af027d012601f8feb013a433c02490c7057222348744049807e3fac04e90cf004643740d4809b21c200ec7d18037111a43a486f81770092438c3da8f3508a2439c40092c30ce905de01d8fa3031e065c14d8f34813b221415682b3218e43a40469276807f026c870802321ba00ec7d181a9280a00fc730809d1e6a011c01d8fa301da026c8708469006e10340bc90de807f463435680b3004605dc86e4023804601dc44a403981162214063847721d20afc15c838121b5008e0e781dd2052022c01f809b21c206a423481b900763e8c01b888500ba00e406880730d4e1ab439d873500461bec0ec80c708ee43a486f83bb102e4b342ab8615087107760d4809b21c200ec7d185370e0e00fa0e7c03b1f46063c0cb92c71e6906a60d490e4836b03340688f35008e39820d4c88508ea439c00780c6833f180413e41858a6a11320bcc6cb09ba1b5c3a2927c82bb207486f40d9a48e01ca05acdc521cd02a69ec8389031902760da803b1f46065c01b8885280a1b3c8f286b30df22004227845121ba10a4a47886b21c9017e29a91708093207487a92288083106c873403f80ee398201dc037110a036420681cf21ba00ec024818f007e113c22e8f350082017c7308a070f52438c86f8feb09b602a404e86b523ca259c0d290288153036401b840d0092063c01f844f0076117479a81cf21ba010402f8e6121be281c87188850f523fac26d80b5019a) (ReplayFast.packedGroup 6 0x9b404b80950bee11c48ec4045840a161416d8269241246eca1d87170e22011438587a30e46258c14785f90bf649ac067819508a20afc23581bd23e9099e13485ed241a1fd42df871084c74d84a8194b0842f13641958d8e822f3fe474981471f5901f668d86f480931e04904402d986623e403e802d0aa60124631407d822e31941589261005a085c5c182b100fa274a016cc330402085c5c1811704c61a34635926118b600b44e9829b0406318a131c1172392099a10bcc33042e098c1598c6284c70ac4131838b163e0b0c10b8be5022e229c2a9926118ca316c2ed822518d208cc4e9813124c2050c8fd84831fd23f4c1d1893507620c62131c21717ca045c453868d0d22228c6358c69137e498411981430a11085e9e18266822f17b4158811704c609cc6329421042e2b32139cc450bc216d413989d304c6045c6228071054a2e9410b8e5884e70aec5c18275071e09ca15dc38d04eb07f454682751866045c04e8c4505760f244e9810b00e22ad43ac4275822e027413a8c44857716cc131427383fe2c7a08bc2b10402098c9ae802d0aa6045a131c2730561019610182c904c601943804273986630a46228c6304e62e0c2f68c3318ca160c2ea820313a601c415c8b1f071e2a3455a8109057a0f3ca0a809d0db24d740b7850718b50ae610182c30e62373a15bc10d08a909ce63182b104e60ace024820084e717b46198c4506c20e344e981df156a01c471a80fb275213ea03ecbe50682089433085b528ea316c098831f0e3e212c03e811798ca2f948e4935d188a316c20082331201012661988a7009226fc139404997ca12fc6358117188a498462d89d30262319411982250bae012208bc2b3170612fc635840d07ee4d7408b42b397ca12fc635947506820adc62285eb05650ade93091c918b6027452989d285672f94a848c67097e31ac40f9090856330cc133c68d18d5080647c8c32822f19ac2ce840d13a6027428981170cd202741e789d3040201c42f58e5923aa42e2100c09d079e13d42f689d304022e0ca3a85c2840308041334117988a318c04e83cf0bda274c0fe80fb274a2e0c17f80710bd64c6c75c402d98b64f0c6198b8313a60ac4a10802d03fa0a6c08b86d085634f0c5c18c3313a619a462d82a523920a6c0fe83f8854b31944e98c5b188a2e94718429b86aa027210bc09d03fa4984334866b188a13d44e980fb0bda0a6c1b08b83021a3fbc1e4939d042d0a6e9308c4513a601c407d8be50aa631940888c76842f274c0388c650bc2085c1b08be50222324a10bc9d3013a2e0c0868df5024601542e2838f242d045e1fd91c926ba311462d8117121a0a8c632822f01f6188a08bc20d2362472462294c9041a083c4538b1513a603ec334807105360e3c10b81168537312ca648c6718be112c2198ecb0bc2352463242758a26274a139c68718d9099e1c58b1e84af1a4436341618d22058211ec36b1ba508de841907b0826390a08ec529023a2e2c7b08a510a5236a208ec5291b521214294823d04ae0474a0985290a4608dca1386930a6a18846618bfd0aae140c33d838f22f20e4c2f48aa8846f1114a13411d8a5204742228529284d04762949427046e0d0c29a85230a52099c4b58d750aae13840b5876d15ee1c4c3bb86fd071e2c4c08e820516e5099e3498535046e148c29481e30a7a381c133849d1985099e31082d904ce0b546b9426789c20aec3b685810eee34143024257847a14d411b85230a5235b46d2849d03c6365c12b8c1d04ce2f541a194270a7a367c2c18b7f0e2226d49218ae7071e2d9a133c52902c5095e294825702c62f5212bc52903c6365c2918535284e14f43a88d9f19ba159c635423d846e148c29484f5047a34e46b68433093a099c12b8c1d02c62f54a1382730c1a189420a85f71b3e15543d1865f287e1edc16d8c6a84e719ec33c839307421554635916105b620f43bf8ae70e560e3ca588b6684af12546d6802104ae2f52133c5290b0216144908d9684af0b641a18663093a10cc3ce92970f7218342aa871f128619fa11ec5230a521a4c66186850d2614a411e8b9d004233f211ec693047a17cc29a85290c5a2aa44779163071e1bf41c4877b1672339c61e87a319fd08f62ab849d0d0a1a4c29a82370a4614a4084816b0bda33f45fe88ef135630f41d0943f04e619ea11bc8b30a5222f2105d2e501c9082600486fe83c7162c49041dd86d6134a0ecca310d1e28fa0e7cc55045d071ea1f83a105ce06e419d858b122a22920dcd44907420b9c1bd829701fe2eda0dac1df0ce6420a092c125137906a62cb80d2834722844114197a95e16b20bcc587295a30f20bbcc471a4e2d045d585872959057632b8a1482b72ae46238bab240634420abc7f10fb100b6a59937680130e1c1c2802d071208543cd8157090a056c9c0802713f628742a5815d06fa0de4255800900ee05dc31d8f41052e05e427a866909e105e629685b90cd20d947de417782ee2b3419c41778b7219f4566852b09f20d9441b415b805a0e1c1c2838902b6057402c82130056120424488e1086a46220adc02d070e0e141c4821502ae473c047886f120e085429d9199041234dc009815a82bb1434231402d805a055c016815d005a16b42d9864d11fe15420aec183011629e20adc93b0c7900b60168b8880c71474031402d8032)) (q (ReplayFast.packedGroup 6 0x184073814f01d2024409d80e3137e05e62d6864d007d04ee0108059239e1e6c12f83f2807300e4a078693282605e459c40e780c226fc073822f23a237b2073c1e101ce0b9c1d083890706190431540e785c601840a780e701ba03a40718021059a087433e8641067613ac274813b031a16ac2d9841d0b1a25b40d892eb0351088645f91cc843b01840a780e901c6088409d821d04a9088603081e1044226fc17680131b7d0bb60308c22859b193c2d541e1a50e0244536417782ee381a0d9cb8900c30b8c010808b0056023400c80290112023c05e800f2a760bb422787c3059a0a0c1c7807903c2049c4338f99000237d47e08f851f5203444ac81b310e617d403086251f8d01861178fa71f7e018423382b50f9d0b3605e801900560b8c010807904260b34a10822f02f50bb605e82e3233e0244a5b42e587ce0f5c58a858904d612b2171d26100420dac011427f83d609fa14fcde10476377a128c69f056508b60919317071e1e6a0b3ce1102ce3f7a10fc1cd1689080610183d105f21c5c38c879310fd07263478d908317001c2e24181844a0d0400841698036007c223953c81f71a14056402581f6009427a89f11aca0f8c34489cf181605a207dc29f0d1203ec1c780fb0cca17b42ef83890c120b943408a1100420d2a07dc9cf0cca02bc07d85df05c61a045088021135a0604304825128960b920c0c021135a17b41c38acf05c903ee012866504de13d497e83e31aca13d497e92f301f60d4407a83c9020e0a7c2ef93a30bda1e5c38d8681142200844b489ad0302483417240fb89ea1994012872104dd0096332802480e748340164021871a0c1403982ed00420c7c406831d0e4a077c0c58617018a0ce407d418b8466141430d822c81f705ec928823480e71a3c01093c3004203ec119821f06660c7c1828cdb19aa27845fa8cd706620d341128011063a02740c581c924c201cc65c418b80e20f3c7fb40fb843e0ccc18f8305004247dc66d8cd50bca0cdc406831d0b92027466c8585061607f417f8f8b0f1a1e543b382011972149c0e4931b01f601c40c54201860a2fd43318499270e1a6454f82dd0712080219bc0210cd60cdc185421f86660c7c27a80210e4a27845fa834d068619ac2c4831d013a0d1c10f91d3045a16bc28285c70c36292c93083890ebe32e4016871d0262198c1a24347a7aa0d0e392834306660c141198cdb17ea335c2ed8225071643641628b2e86870c141a3872506850d1ea7c82ce86870ccc18f830504660b3c1068cd719b616cc96891d519b2183c32c433f871a077a19bc02106c2474a199c80d06120e34010880d06c20cdc119833324a20ce411a830515b90ce618287d6866700841b08233066605ea19bc021101a0d84185c30b0a090cce182935a8663176c2f28d90865f0e240ef4327a6b605ea18fc66900410c1e3488d9c860b0e2c15080210cd220341b0838b04660bb418c8408849b1214a824241860a0c1a11ac241046a416c1269062846b08ec11a906a84834144827824120b10c761b091c90a4a01d218cd4b70fe50c1e4b9899503a22672182ca550e062932176c30910190b86571869315490b7e40c89da85ab016492b42bf9022307215ec2bd05e62fc215ecbf5057a14a4293809d138e0d5460942bd8bda300415e82bf183d0b461c4802c857f0e24016947524124e3438b8c1b0f2618a495a8c18857b1a1c5fa42bb8d1e02b2156cd1b0065079e15681e723f1084e0158019042500c6018839085672734158c69300590a9600483c708860fa46ff429b8d0e15da14ac10f051f080c17e82bd10ee1c6213ac68f013909ce10194de846f156c8aa40ab815608da104c20917c5024e1a9809284e30024203426d86ba5112135c59511f909a63e189c08453534c24341b782122ec20dac6871b41055e0ab92d0832b51b460e417383fa480a056cb93184a02b443681730bb617841148bd282e73c9c0ca851102e62f4a0cad40f0a222f4c40f851117a6025c5c9886d032a47ec0798a5117462e940388e43071e19ca0cacb990b0e2eb4a078bcd032a027419383d10f2a1d9c0da8ba324c219a45e184f5233906d604e809722b602445e14195a81e14445e98b93012e0e3c8e486731746077c0ca831d178610040da419597322eb45e48c9f0866421a04bc0970a222f4a04bcb9328222f5404b881f17ad025e5c98c25012e02b65e7886d137e3c9a04bc195179a3c9ca088bd5012e06dc1c480ad17461784134935d013a048c0798ba504e24402134cba316062eb453380991786100441d8f58815b2c0c5d68a67013250445ea91c901e6027409182710002122c05641b7a8222f544368c230c1a2e642c38b03005a09f413485f90f4e1e440db8bc3037a08a65288ba2837b197c27141b7a4c22e8c0798ba50bc201c47414097a8222f5433484f510da308c3068b990b0e2c0c04b8485174617840db802d04fa09a42fc910d0f4e10043b18bc304521a5c5d284131d0506de4368c230c4e19a42da80970cd60d8ca1f857309ca53040e3419582e62eb40ca802d0712299c5cc858716062e4c2eb8294832b2e6458188f1172505ce4368b88819f0f5c9ce40978cd6255c3348f6701e621b44df8bcf178638c48a24095886605cca6c88e3241a06dc38b87110e321e8c8d787230de645ac29f92cf033a191424f84a104d6) (q (ReplayFast.packedGroup 6 0x16249038ea104d629a40678c848147028c96840ff81fe51dc02d88bc808316242f68041226e109c2d540cf8bda0c4c07580ff020651dc7ff90451f6206ec0a381328147162413593df2a764a1c0cb80cf0da629a45888335053a06a2020c5890b96008c05192070bda44bc13593df081a0c4c27a8025085e54ec1eb83e70da601045348b1101d603fc08184cf1ffe411409c9132834f2ddc16282c91675058e9e18162834352dc0bd419f87a2080c2f682010c8e19242d293eb069d06361cd8cfa82cb33a46d88cb482af02b40108c1e82972a0c342925280cb052c337806502ae0c620a5c157031a00842ce819f0baa052c5c88b01042a166c0d5414b8cd60cf43378065103e06340cf85d5034e055c010859b03421e5c38d9209029630c41c482fd153a04244ef414b8042055c2cd866b067a19bc0c6819f0baa069c032881f03421e5c38d92090b3a085485782f505fa192485e840102960b0c5a8414b8cd213d43378065103e0634010935d02ca0ac40a58a8107122b120cfc1a700422f2c0cf8157004216746658b5b040a08540d5c2c3215d067e0c6819f034f19ac337806523961894a0394fe83433e2c6c4832116b9055e0ab81a0833f17540cf41a18cde01945c4866f00ca0634206859d034e0fc40d2809101c606820d3c66b0cde063403280210b3a0d8c206869d01220e3c0109183252a19e43e9848f0cd2037433e840d111a2574189828306560ca40d38007230a074a0d3c40d111a10220d2c48f291e4a520d0c40d0fc9067e6bd86931995035e01091b081a33b0c9d48fbe80cb019406b819a80cb066c0328a8300420aea032c18d033617b4038818d0bc60194068419d80e217ac21282730e8d063606d818d033735fc3498cce831b23740ab8a5082cb35f43498ccc82af233c3498936823f18840ab40db8d22034206bc68f145103463478cc681730a1c145909c816f091c7f440b19cde3b0c2de8ed4812f1a2c04b40a397a20392043c3a1285d02160ea809c810700841b140818bae510203fc12303be05440b2400b81a2047c794400180021a34005400d844e0822005c8d50d160006000800d0fde01fc084885d0042002a03fc00d11aa003404388c10fde0004051884700fe020c0408085033a1bbc37886db0e1602c414982492392087c45b40b1801a028c4238081010a0a42043c00d0fde000403f80830102042c0ce86ef0ec64e1c464808724c222da043c00d0002020c04087ef021606743768723010a1bbc3b18087235e4b2446688d50a1e12f43248375113213041e5868f11760024473400d801a028c349884c801b020404282c3001a02dc148400d816207fc00081d1001a02b205bc0010e1a1bcc0418081033502c6000808301020214161828d0e1a1a4c379819b0396201a051c0a301620e1c01640b181460e1c1274001800220d40008693104d028e0518001016202dc3498834816f028c05b8951004202b405c85ed03ed02e601080ad0212201a05bc0a30d2602c6000808311aa209c479802110ba295c39486f3036e1fba051c6870cde002a03fc8ed0d26252a006c021043900061c48000801750e446a4001800250e41214001871e07ec41f8001001619f433c819f074601fc06385ed010602144fc903701ae036c1948ac8801700040fd838f001a27e4051800b010a020c81c89f906ee06b464d9013206a0ebc11040a380020e3c0fd800d13f220fc03f80b1016e15b40518c9e816f00041c781fb001a27e40588677107e01fc2b980b7078a028e05180c6816f0e7404180850ca60e8c2f68323206d02c60fd838f0002003433b8085010641043038083010a16442cc88df207616f41179026801b20fc041808122da09f43018601263e293c2a180a30b9d00060fd838f000209f430086790cf6101498f400183f6069c41f866f071e063c05880b9016e020404281a50a8e003435b818d239a4c3c23284d50ca63bec07a85f30bfa00040d08f451e3650140a286d523ca1e2437c86190d1e1c9a0d2c0210102021433e86790c1a0e8c1ff85ed1e7606ac1918efb0ca616042fe81a50342000478d81450fbe0acc40994ad01e507ee1c78211034e0e3c0418087010a40f413e81fb010e020c042903d071e45b481788e511be020c04390490b76412a110c8e70d1e2352108c0870102021479f8bb904fa084433e867b0d6e17fc68542118102021c0428f3f04fa2ee413c931f005e10142f6822304423d6c7a8862103563d5c1678efd09ba08447a54255812215ca127c6931131090e46a821d8d0e25420fbd2e314ad078633294270d16032e3328da9004202b4102866528de032c0579339057e0b64346849a8197008405682050cca51bc065868d28ba07841bb8751072600b490482db0e221af43918cd704ca0dc20f0c8d111aa0084056838919b200b42c2804504cd032e141859d0cca063c00b85ed0bbe1a34345942d004202b435182150e6207dc3e281e109ea00ec10e8cd9004a16141278107021e4ba4065421d804202b42f683770ea209c41c9802d2406331a0f0c5df0bda199c421863f26e906ce0868a3a80e701cc05640d58d0a263a068c0d101aa3a4a0d4c60715a6182a0b3c24316d905964dd8f8e82a7098430b415182ca054a0a7ca7f0bca185a09dcd1f02a2059a034c3db0b5201a2073c0ad24122f02030c1b305c6) (ReplayFast.packedGroup 6 0xe1c048838f27c200442d685b30c9a52e496382ab0596236c9db88e080230a8c31e847501ee162431a80bf01220a8c31e892b00222e240f64011854603dc2c480bf14a20fec117809100b616a4326863d12560e3c154838708c61fac2a892ad0676004207bc05b0ca6024405f8475041e0fec2598572817f0244151863d12560e3c8e1847505520e1c02d83fb0506022c014800f025a15cc3128f6129a208bc405864d0b5601dc07b92930382136441580d3017e1f543de81a3007a075c1ca882081ef00a45db405b8ca2024423a93b70122193c2d684750b5623fc2bc8077071e0e1c1fd8a5101ee07bc02d40f78ca20bac1ed953d0fd5004606b80af0021016e32780af06c60bc406b88bd01ee20c402d41118fba192c3d293f281cf1c4c07340119c0e519c0888365002104a605692090059038627a83c309f10366020812f186e335c07080d917f21a140b58cf102522a8a097c2b1008204bc3498941026629441c78d1717de2b84283810900e21b749064133801a06d2097c2f30d1a46c47034129871e00c2070c041186e036407082db0e261d5c904920d03fa041c084855d1546327496885b319d60f240f8838f17b2114c59640e199ae30dc3e280451c0e47243428c8b19e2206c006838f154503669f88024812f168c091935880ff3d9c4154041997a1a4c6b340398b6e10f201ac0e1004b009413a8cb0804b49b401a8cad118629440128fba806b230c06c4025918616d40128b8919290096640809d0a16276c0108b8d00e200d4655868301ae018401240358d720672012c09d1902142c6568ca50a5a2472011c00d019602bc01083630cd604bc1508e070b7200460088195044a5462006c03100c200345668669006a2942006c1290046009446d80c701c6008c01280210062003400d879b1712529a006c023004200940188039239e00342d5819717120fca006c0210046003401c81fd1da20184368803109f217b406585a9083a01fc3fe85df0cae025a01cced10c1a032c0108023004a003436885ed14f2039401c8e06804b04bc0108019017a084c03c81a080271dbc456400d80c2008c0658021001a05d4a1f83a10cf630243138c0f0012004a011c021025e077476880cb00460084030803104fa04cc4df8e070bda183401c402380c217b406580210bbe009402280230f8a1c4c24280e503fa0102073c68b01cd04ce007880f0e9a443a097cc55054208ba094c03100c214ba01ac2a1004200ac109822f0b6610ac0d04013804216e401a80310a5613e400985df04ed004e0188035077e26fc0658e07002619ec60494c1121e038c44b84f90a56178463e401395f218f4009854a80ff183420e81768083025c32182f5178900d6065803100c22e1405780210b720d8c335807e8063032c0188061015e4d7499e80310946018401a812926ba01043d68832808300c49748021006201841b280cb015e04cc25189bf10ae00d40948f6700821ba433e83a30712077c0a880c480831cfc02041298062128c01091890f3601544b792eb0a4a04f201ac0310946283c02a8dc2806300840188dc3042600c46e180cb1242193c32694a9006a008437e81df0f36474402a8db906d6451c0578141008100c601a8133019653246e58129094a154429884a500424bf451184cd0062502a094c0b30266467c071863d0c4a05e40659199016604cc8cf80e301ba236c3e9803500421e6c29d813907de16a45f68dd1020609141c8812f025104e605980210f3604cc8cf80bd0b56193418a8c7e8167236c31d80e90cf2216c7b08572806b19a409c80b30b661324a3987f30cd204e405985b3099251cc61186270b5a163ca648133019654341f78035071219ac8e4919f01c650bc6a3832902f502ce33591c9026602cc1f78bdf020502ce2d5858f060202cc05e9417233d04e6334869d00420e4409c8bdf2982071c8d841398b5616cc3268055016504ce0658021026e0a941c84031861e00c2094d11928ce09bc1b391370bbe010202ac055020700845dd4097812e28545ed40cbaa76231a011c139070e040c1798023071e1b42011c02303fa5082011c1392842081c2c480cb0266008c08185ed008a1f14389920902520bcc3b085df0cca0bd417e864905ae068c5888689151e26fc9ce89af0a5615d41e4915909763142099c10305e61b4408185ed008a1f143898589041607f49048f7d0b12082c10381fd020601143e287130dca16242f68a6f0266194a09cc10305e61b42099c65105ae4e2c26840238206008c17992188207058ca0840ff9656033e1c38c2e8197083c88880e4808b1a04346868b141a337c022868b0d1a018466a80cb01222cba022c04517b61a2c2ef85ed0d021a3466f8021015a0b6c3e88a0d1972195c3339425004a457c0f189bf19aa07d466b40458cca36a4a1683a10d161a342ef85ed0ea2472c022806115ae07841c38b2e808b009411540018002011204ac0010129028e00081c48047162401185aa8083052445e40238cd60f5c011800f07ce2c542c4826b0bbe508490382e51a6e300c07f83e30a5d008ea1080a3004617b489787e900824f7c20685b5240e3a8423b939d07c6109c2578be10cda44cc96687450d5e033c044893112363d5427e8a16819f17b4897840d0b6a1fa423b80a327be4e745f09133259a1d048c683e707ae))))) (q (q (q (ReplayFast.packedGroup 6 0x16141418cb9118a085404b8389185e000434282671989025e4ee812d197608140948cc1050632e464b8a9b03be2ba404c8109012e3e1c78b824d008904ce141812d1976047c020813317e64f0c5c786c906421e5c38d920905fa30bc1c48a9b02122772099c12d197601042c18121197204b465d812f171e08149ba9242825f00842d0412d823e007c66081298d1e32e208fd5351985045e5c781118042483a082c32510e103e6990813f0952134207bd53b0c61005e00b942c81cf0c5492b40e587ba0fbc58a40e18bb2011206dc519008901d60b18074815f0f3c02240978212080c10f94150db1019605780971b0a007c5f380651b0902be04b8d85003e3324032c065029500c606580310eb601e204bc0db0335023604e90090159018ea0292bd10010186364815500c5011644b87e1003e201201dc035282600ec335866903be256401089b70246368c27a833d001e2e642ce820305fa3e1c38c8033000e1d9c4df84bd23a2125c2eb89d7012d00ee0108b9905c2043c4ac812303be3e6200bc665002e504c00b803b015e01143e2878f0bbe19940108f8b007b080ca07403b95ae005c33280e11b5202bc3328021001a0184046803d1711005e0738ad701ca008485d80e701c2005c02287c50e2600ec3458203025100ee3328021070e1d4401d40e78cca032c6d440e58cca1112070c6651b52038425f80af01962b5a070c38f0cca36a4006876f03c22b5a06cd2090565033601b8022817f034c0a383e1022d02f6351812881631a4c012405b8e8602c200fc01f00b62be204ac6931add01f6186866a803f19a402d80230c7a11dc00f8427273a025200fc05b017a008c31e8477017e007c066809508ee116c03e40cd80b60fb200fc05b0da2016c00f815f004618f423b863525a24a1c1d480f7253102fe8d880bda78622047b3866b061205ea04ad2870c6901f68d48634803f007c8e794c91a36529a02dc38f03be19a403e809100b60a8c05f85b280b703343348f6707f61624117882b012a035403e80cd0cd20244296838709160e2c335812303be162c008833d0cfa294445486f700b501f606686690cd63d9c2c5833d07f61624117864d012a0e2c9ae91c9071e00440ef807d017a03642d4945101c20b2c31e87e30faa20aca4384d108ae2ba433e81070726238c0c98abb08021e9432540e181b203342c5838b002201f48e482a3233d0366066838f01b20e1c8e4858b0716004403e81890cd2077c7b393e107f6162411785b3258e132415582cb0c76069457880c50532263c1818aba81b303342c5864f0c9a02441c580110a961fb403e84851599033606685ad054616ac048820d01b246c40cb8acd0ca6532468194c7162903665ef8acc819b52142d540c3884e14b205fc427159902561c580cd0cd60cf433484f5012a0e1c01680ad01220e3c06180be819b02542428091159902561c3838b236219ac33480950b124e749ea84c3064a194a04ad1c907162e942f680ad26ba036404a8cb90ffa286c03885e1071e077c56a81cb1c8502561c586690bda00b4056935d01ca162c1c7801100fa03840738107019a33646638c99153e234404a40e78b160e2c008807d01c246c4335838f03be193c32691c9174a17b4056935d29920fec073867d03120e4c37b8105022216cc107847b174e03e2088c3ef0b5231fc5df80f9842e2022072d35d071602b42f680d9239246c45d28669299216b42d581971a06209407b838f01c903dea9d86c081cb0e2c8d883fb045e19a4335801101ca19f41918bec81cb03848e4935d03124b1c07240e783122e943278589045e036407283a7067604fc00d944e81cb077c08884010dd61b0a06cc0d91465038649f81ed2a1a0e9a03ed4c90f860fa413485b300fa0aa407c8bfa819b483438b879f09ea030c8e480cd13062ac457186c3275a19e406c860d0b0e06f2066d20d0e321bcc35091c9019a072c0b7819900e2213a066ca351006280404a8a290d0e24fca868a3a8187027424c90092686483205fc2f3017e1a4c016892315aa286c08481cb0d0e53646b78d63023e0044a868a51127e2b3205fccb9185e2a6c05f80c303fa16cc33483c909ea079401291c90ffa206c4ee40c3992e32fc1798011185e0b6c4658cb924121c5c38886850f461c8c66293ad0cfa19e4a868041072618341b9881502e232dc2a68a51127e0efa05fccb9023e168205ec387005a02f416586931146226c47040bd870e00b4046807900220fec04882b1113630bc3428c3f275a08bc3418a51186e1f8c2008c2a811b0e1c85d80af008a03943e281fd01cd01e6a138387006e519c00883fb275a018433e9295045e381c01e839308762944470899701c60a040fe82fb02b6188ca97403d817e00441c383fb003202f40618135045e033403c80f70a62123c007808f011200a400c808d01161f0c0708851007903de06180bd28ce16cc0fe80f7083a123c3e1853281ef003c44e87fd1216218c482850102b9033605f83fb045e04d401b8011019a16ac32780c3017a4ec411e40cd801e023c0448029011a022c1f1880f10a214bc01ed0ff22a63d74887904d22b242248ab8fc3019a00f415a81e9037e03bc1634037a8ce00441c383fb017e0e8c1b28231015e19f401b40bf802228da02dc68309b2219c15987ff0ff603cc41688088023) (ReplayFast.packedGroup 6 0x29fc03f4017a3f6004c00e8017004600f4006866b0cd2007c00c88b5005204b4010817b29824cdc194832d071e19f4272861d2392130c26280450156358404384d920fe00fc2f083af26bd021e04980f2807f01c43668e46803b005c0068669003e0064096802114fe08d4a60822f003a2bcc43291c9098600ae0558044802f1a0c0064013a3f6008c01e800d0026007c01082150cd619a400c812d08120ca4a60801709ca19f200bc00d0cd23d9c009801f0042085400c8029025a005c08e8045001a008c01e8669025a19ac04385550bd6007c01082150032102419683291ece13d445a85ed007e125c26184c50156358426c83b1056603bc4ee40178c3a05ea009c38f004600343358669003247ec7b3801f005204b401081890026001c8e891850bda20ac069862f08ae175c567809705662ad40c88a888027006400884c702520aaa008c023001a19a47b38019116a3c448ed817a801b22d401185ed282600344578011088a0424066801280230084a078011072619f446d802904a9004601185ed0052019400c809f116a504c00688af004204b408b8a51008a1754101802a801b006445a802900ca008c01e85ed00420034008867d0726005c04f8110802f008c01e88b5001a00845c4838f002d027e263938902e6027a00cc023007a006400f800d11b6048200cc01915f1024e159899f0126278a044cc6f147a1e0c6c9404b805a33646cd892f16c5006604888db0032265a018c0c509b200c40ac81451bf608ec6fe4031853e094c6fc4019805200c4096861d004218c41c79289003100c657c8091016500ae0848acb281d00a601180291ec2231c04480310c7600aa018cf61007a007c006838f006100ae011803d00523d84463812d023e2e24252856f004200ac1c7953d02d21b14713402b804200a447b8f6100561294096804a811300a47b08c228097038c01f402b8ade031a014c023007a15bc01088b50052007c0068011071e005c2449381018d00a601188b50bda04b4010804b01220394015838f0c6208bc0448135003300640148127001e219c3194089801e4e24a0988af159e0442025c12d0042012ca9b9345095618ec47080e3042a00fa025c0e5001e022401188b504fa008410a804b296e05ec05d813501fd03965c48a5111c2038c02283f10fc9012e096822f00562e2452888e108f2038c29680e4804704b40118387009600340ba83a105ce231ca1f82f7071204042a294c08097008c0968232804722d41c381390096008c3f9801f004208540bd4101830e45a408091a680470e240258a51008a2e2409681172826008c457801328be102c136413980962e2452880e31812523c33c404b870e4a2402541358cd210b43e6404b95f20064015802102f6086c00f804a807b00848d8803c8227008406740ef804203cc16d91c11342033452140cfa312033a066c20524121c5c38887a30e460b6c13140cb8ada019201ec021007a032c066403d804222bc01e88af025a045c0898021281e22bc2f683ad241203ba096c12d26d104ce84e8f2d050e429a097c03b178d04b69d6893b2a02012a084c2b1021104a606e88e08243012c4cb411f89521dc203cc17f00c9005e00b8078823b005c08e4117802e381a04fc017013d044600b887a8213005c61e40ff802e2152077c01717d500de2ea80448063005c010803100f200dc4df8207041e0ab42218b15232a08f2074c4a500c9039620e804481af1d3c03240cf862a0862054d2f100c9028e2a5806481371b84032409981ca2fb204bd033208608fc715408781ae1494189801f004219f433c83290dee47ec7b3863b08120854003863105060e3c5c4918528a2074a037cd91003e3672035c10b270e13f43aa4063805e21e202ec203008a17ac02e91fb20b101760318203008a17ac03790c100ee3964038805d0b3a025c1f884c91f3e130c25b80870bce3cc406e806a812f0bcc2ce84611e621a6c2968f9f096e179c043c0ed01de3f9c7a0902480c7080c02285eb00de43042f690b100ba0bcc2ce84d5010e116c23090bf1e621a6c7cf91fb20b2200403186b11fce1cd427384e90a9642f486180a9077611bc812408787e214941b5406f89ea01142f582030cd217b485882f306d5017602285eb04060f3402e90b900ee396202ec203008a17ac22783cd010e1674038809700ba42e485783f101d2130c035c48d291e069464790c30a9628ba02ec097040601142f583cd0bda01bc02e806b089e021c2ce82c1216242e40bd83f124d2130c246822f0c6e10dc86285b529fa42d48e580a329721f9a04bc045012e105c10185eb2181025e02282030bd642f2043c0450bd6080c1e690b9040601142f583cd0b4e1e4c3e487970e36113c2ce80771cb201142f68071010e506442188bc810f4d742e8404190b231fa004c5ed023e04b465d81291982025c0208bf327862e3c04c81212342331404d8cbf159e30bc0048086813704a466091a1198a207c08f40998252330446589bf241d010608b81291982232c90782f3062626fc04d804106c6060204bc1291982026465f861f008204445c78097025a32ec10180810f2e1c6c90480fe813304445c78097165632e40968cbb0252330404c8121159e033a04cc8cb137e168204bccb9012e04bc5c7409785e604b465d8b8f02523304099861f197e)) (q (ReplayFast.packedGroup 6 0x47f40b881b100a2010410c40a58bda005c069882b001a058c32681b90e721eac14b80f305660e4c8fe8171014a51cc0d8848701ba124442d877c814b003412b861680ab05140068163062614b400b91fb091a4d6c07c8055015213442ee80f50252193419486790b96102423b821509260a0c1c780a503a501560a2800d26b612348fd852d098a05ac204882b00aa4f741c7890d02661f8c07f862e82df4a1c968953b013105ae0a28329086e19ea07ac0f50cf905860b0800d053505a6055838927a5059e2b8877c81bf0e24a148205021a0942023c04723aa037c9d48654826700241888ae90d49042e099810a82bf1a1c4cc415d801a1a4c183415b9092059a0a8c565011900fe01f82b2817b0d6c05e412d8aae157c00c411b8cfa0c8c32940178d06005a00fc01f002d044615e80168007000c00b41018a4e005a06dd1b1002d020e041814480f7498400b4049a836005a007c00f009101d60608475022101260aa80e900ea01242654075802e14a40ef898f02b600ac00b85290093056c4c781df0032001403d8e42804701d40a2400f802e0e3c011812d0a520e3400780190152475402480710d26036a007c017001e02a2011c38f004501ee03880498d2627b2011c11b02320e2451c81070046055400b801900f601c40ea8b9f167630fc0ff80db003e069c67d80e50091036e5cf8b3b03fe085467481131cb1008e00b8079239217b400c80db00e205bc36c871302021a4c5cf8023187d0406591920d161501fe3498019802e36ac00f8d990226005c51d8dab003e36640a880791ade04040568cdf12ba01c400c8b69070e00b403f8da70c3e0e3c6d0898f03be03fc71d4151802e04040568dab003e366404e81b302a104060b1895d070a435c00a8a3b01df01c475640db81b6289c0778a3a81b7040406d8d6e82b7487c9d480a882b345340068f26828301e40a04155a392005a0a8c5ed015e0a3a085cb871b6902d608581cd0169044664780a2807b2dc401e8109022239420a5c387071209020a4c20306a904e609c947d147504e62af813880fb01f400b4085804a021416f41458cd6005a09cc5591435022e00b91c9003e1232029c08b00a504ae07f8844814703a405141178bca01fa07ac3fd268e210205ac58507a202d2071c72d087d01e69ae801680cb2b945de406382722442029c08f00c900f682a8e4f029a3f9200dc0f527a5001600b8005001f007c09a4005802e045c007801b000a00f433591c9020a2e241e083f4807b00f41c7811700360134002800f002e051422f8b15007a0e3403b9193042a0e24167865303f225849ae8aff0f96004c0d881491e823804089870e800b013408b805308ee00142e64053802e00f400d804d022e01dc007812b0c9e16442ca854912c24d7457f8063089e11845c48143277e21d41af838f00f20ff4029817d04f1014e9ae814315fe03ac1c483a30cfa2ecc25b80e70026223c029857b01c618e43ae90768293268c071899e825701346868116802704ac0908012828b0f546f4404d97be005a01ec017290a005c02684750166149401e800d0af100f600b80b30a4a130c02684750eca0ff401e8064816719a400b404d83be02cc026813c8167005c5cb803d00ee026c02f81450166048483e8537203902ce70a85371c7900f6026803d025202cc52c8daa828b39040909080807b045c0268d2d091a0f643b292c70036003c051825b297220e401e80970d2900f60108f15007a0e4209eca7f01c6185a026c017022e00349ae861f17be23fc02694b901450136007804d27a62e247ed4057802e19ac334831d06c5014e0ed8f4720d2179c7d5404d802e045c334866b063a006c007804d17120fd454b81050781013600b811726ba0034334807703be13245ef92c70036003c02681430892194c177813c809b003c9848b8907e9006e00b811700360f941f5804d00ae014c246935d001a187ca5c8bdf11fe028c39f813d29ae0e24055413da7a61b0c099d40102421baa08bc133022e04f41f185d7115d04f6099811f022d04ce09e81330d0a1a1c2eb8cd6826704f4099800d028a175c6d04145827a04cc00686930bae33c20a0c687001104f6099801f0273003495f4133826604d4a42811f022636ba09ac3e31bb504ce31b948501c2038c24683e9039104b607484cc825311d41fe409f813e009a022c4230089049e209804480db01b4022412188320112038c0710089047e2f08044822717ac022411188220112084c41f00890406283804481ff100402240ef89fe0112072c5ef0089038e2f18044819b14d425a40b98a6a112a059c535031102ae29a91cc80cb1544032409f8882019204bc18300c9024e2558064811317b41574087861a062a024c5ed009101be037811680ff17b4567404b801a15a201fc5ed054d00ee2f6831a805317b412e40238bda527a00ec5ed073100662f682b8802f509c0068da8802704cc0098f3d050a3d22009c0b9051100463498da0801b04b401080230bda00a403288b5001a007c0098b99003a0e3c008803b002d004609680230bda22d4006801f002600741c78019002219a47b381df12b2472402280ab258e130c01ec113055500760108b99178e012c3498b3519d630e40409373293d005e0448d5880270034334801f003204b40108013002e08548e8838f03be) (q (ReplayFast.packedGroup 6 0xb4018807906ae127432d888b0b0200e4681808a80a7058c03980bd020e00f62ee808a8073058c056895d00f20854351803b20b2014c023401d80f200c402b884102c6003c056895d003a00e41c7803d0bba00ec023804d019e014c82c908b025a4772029c05d14fd011e420802b026604b48aa914b024e3b4a01ec01d00720e3c007801902be022c4ae80790076136409f8fdb01f100ee4ae80050056044c53f401d801e015c0168163015a0b6c00c80b30062041c26484c500e61c443b5801d00730e3c0ef401d92ba00ac05984f500f20e3c099801d025a196c095862e806303a402b895d001e01e400c803901363d043438009006227840388a928063044c0188cd5012634da01cc07500f215e2019c00f02820062018c113023e0394037401d8126194c69b859114fe25640898088801f47ec00e803123f6003c00e8079243e001406a88411c86422c03881388063257406a802a803b003c05991fb00ae011c01d805f005600c400e845d0362131408a811900790076239807900be058c0458067169200cc1c7801d007100f6239807900be023c4208163026e0e3c10a801d00722d243df83aa8073210407e8053007a04e40e190c28063017c018805b09a100c603c8f4102e2011c02f802b0862058c24b84a70a8200e43bc838f042a007438a803d006100ee02b80b3008e063c03c800f108247ec18984b700763d0402d80ab000a136409c8ed3201a422c7e2806d0f7603b405040aba97e134202dc115015500ee8fd800f00ae02cc023807910820e3c0b1803b0362464c01580f909a219342d58215003a00f409c8045a186395c08490b6807702cc03c84c9098a046499081af00ae02cc02391fb0056118c1c7808b24ae2be498f801d002600f44d3403982de04dc05c400f8d0a003a014c6851a69000e3438003004a016c08f80390c2216d40148b9b13d2043403880d10b7a25747378df5266208ba014c0290006007c012805b0cde183495f80af00e2007c08f85b5002e00ec75c8829045d00a600f8003004a016c08f80390cde1834059812513c613d410180af0c7a537c16087010e8e00a42de8044800701e4004805b01fe047c3088613016201e400489e913ce278400182368163016c03c800901fe047c03880b31ece3b0a02dc0390c22016c3428cda80b7055424280b309ea007c012868519aa02b44f08c990b06175c15b40398072058c531403b80e2016a01cc0b10d0e0c4c30986110b6a19bc30680b519e60e141d2818d187600ec38f878f007231641188ce515160c8459b40b5862619bc05b8671016902c605880fa816f183476840b58b6a08cc1c383a5007102c617980a98626036a041c007010502962f680de813317b405a406b8bda01aa049c1050289021e043814480e717b403940018bda0002048c5ed052902362f68926810b17b434f40698bda167a030d185028901662f68fee80ab17b40b64053864a0512028c5ed05f9012e0b190d68083034c05f814704b202da009c013017500fe2f691b2806317b406c80f2800f02cc0a28007020201e400681630626005c0b391fb26b6124c06e803100965204064804102d2014c272867d0652172c01f822d00a1014e0a28007020200340258041290205a4064801723f600c40b3849301ba4d6c0b183130ca605ac1748105007e4b14028c21503620a0c0e9404b800e1934327816b009619f4274833a809705140b58031001a001c0b38101092603749ad91fb002e01e40b18313065613cc33b85cd007e08b410a8283071e074a01fc017001a0c9a018c051007e00c40038101001a058c0b3848d092603742d582ad0b12012c065818508c501460188007020200340b185a92902214c0208051015647ec246846103620b4a028d48102ea0b9c1d081b903e6247a020c1450196024c08d403f800e04040188079250e334c2c581cf037200fc1fd94991a7a44e402f80d6807f001c080928702c600c402c80f7001a01a42464031800e00340188091059d00c60038101007e19f4272816b006100fe0a2800702020ca4018cba502f5001e00380c30082001c8ea811d098600c4029816b0f1605ea018c007099201048ea83c900a203d40a2800d02c60e84194832b02f60b3c8b9838f018a00c430b8457007e29fa028c007001a04d2020c145000e058c02084c3019e02645f68053064603d2020c0c3000d00760b18060800f015408e8163000e048c1c4838f028a17b40b19331020e014427a800d0f6210240b5822f092e16bc00e80410e321a3c786815b05f901063b384bd016100760b180ad23ee027405e934f14f5001e0a2805100aa47ec020832902d64d1c33e8007071251cc35b81b101ba031a003c05500a201040b5864d23f6005c08e800d02c616ac003801d010a115c0a7824b011a1a4c994401d82c601448fd8017001a05445794007828a058c194867d02d64aac19291d1107207ac4ba89070b6a1934196800d0b5600cc003827f019a08a4097801d1c02136412c814f1c7638e471e87091b8100760b1800d01e60acc01a81d905b6007408b8a0280a300349ad4041a3f6005c08e8163081220ac06981fd014a010422b81610d8d010620491fb002e058c1c49473008219f402881b1122a0cec1c7853a80a301441c78102808305142f6918903fa058c1c983230656194c3d580f30566) (ReplayFast.packedGroup 5 0x81402c806900020b4454f402b821e067a013c005004a05643428b3b13da081401f4007800e003e00d8062800f002c003800f02b2009c0868a38801f0564013810d02bd001e0ac8027021e04342eb80a9001a001c0ac820300ca0444006800f0b81009e0ac808102b2080c3cb80238e36014200ec68717ed006e00f80128033034c03e817a8027020c6d5400f800e1a44018400b806a00160078005003601e400694b902aa008c30f8027014600ac01e8053009a00e42688077258e002c7ed93d302161b0a005c053007200ac26892c7003601dc059807902aa008c0078005001a52e430f802701460134227848109122e2400c93b1021600743ed40058056006c01e805300f20554011804d0072003c1b6848d089e0e1c1e3831709a20b5462180a700ee00140058ca70d2a2a6401786530b2209ec00982411f3241ac82c8f2920ce010c57681e6805705549d4801b0166055403c8053006613249ce800f00720e1c073804d005629fc0a58037040a00ec43a813d264242bc5b883688077006c02980b309924e74026815500f2008c019802b14fe003c0a58037040a04cc01c838701ce2dac006861f0412263c2bc80a30abe011201bc07902aa008c0ac4033803602cc264939d00f20554029804d0182538403a80330075006e0aa801b00724ea403b84d08037020c0aa8037091a113c00783890166013c02680790032006c2648047005618bc07086168037055401b804f00f204a40078389009a00e42688765000a054c02d401980f204a40078389009a00e425b8f4100364f4c268801901d6001496381391ebe422c2f38fc4806f017403c804f001a21040268f4100ae00dc002908b0272007409d405d80f2013c0068841009a015c01b805f000a016e84590870a6e408201bc079009e0034420800f0712007c0aa81330c5e29fc09680ff006e455202bc00f0712003400f8155009e013403c8047005618bc01b8a7e809f055403c80570146003c04d809700a60134011807500b601740158061009e019c1c3809f04820dfc43a801280cf016c03c802300ba013c026802b001e243c1c3824106fe004a02ec45b01162c9a02dc039001e134422d8765121e18f41be93b90ca5015e03a8079010615e2026c32f001d00e6007832f0166131408e80e9009a01e4041803900a600f401dc03b008d014e1c4800e807302cc08e895c806704a43be40318d1e2fd200ec4c90033001426c400f8106055400781df0071003e02b800f003a014c388876b016613d403c8031108200644ae8163006604b426f805b042a1a8c86181211cad016e09b808a8073015c007801d00a61c4400c8163015a)))) (q (q (ReplayFast.packedGroup 4 0x7c059810100260034015802f00620094000800902c6196c24c868519aa2fd40118cd70c3e00b666c80158b0a0e1400a802d05ba47a404640318d0e00be00d80630036007c01580b300260034080803100020024017801b001a00040b18bff004a01ac1c68aaa8063002c00f80b3002600340808095003e004c242802b029205640b1869302ae004c0068d3b287a1da436f802b002600340988055005f0e344c7402b802600340af8a38804716d42eb8225046639ba00fc0230026007c015838512ba00840b191fb0062224c0788015022601c472181cd005d00c6015838d00560084575801f0056012c4ae80710062077c0898a7f1c6d00c6015804b12ba03ba017c38d072d00ae00d80010047004c0068022800b00140434027800a0272012c0050049008e343807e800300140ac802500c6080c00980b3001a13d40008023015e044c04886c280470014012807b00121b1c24c84bd00461da2000c001002612140028063071205641018025015e044c1c78085014a2c6a000c0130002018c0418159005e02cc30f84f5004e32640158a9e804f001401286851556328c67b809913d900061c7800500c6020c012800107a205943428c98800300bc059861f09ea009c000402f800e12c2015c00500560092000c00519b223440128159165e) (ReplayFast.packedGroup 3 0x640178239006213640028b7080630cfc003402f803e01ec86c802f1fe605343d79062805f058c0a1401982c6008c1608019020e050c0204003800e00441c5801b00061a1c3428cd501c62cba010c00702c608ca008c00f003e0044003802102c600bc005803113da2ffc555807b0012263c0354031805e004400380210bae058c01889cb044a08cc01940318022001c017838b006100ce4c781df20c500c600f80070042002c018870514ba072c03d806b16b100c600f80070042002c0b18a87163201ec190857f182900be008838d000d00460178021002233c2017c01b00020574008402b8d260002011c0490036)) (q (ReplayFast.packedGroup 2 0x7c002816305e6003c00180130c3e003403d800b0d2628ec0ab8d6f1b4e197424c8014800b1a1c00f815f0006004c0b1800f0c3e003403d80250012196c24c8685005a2fd2001c00300520042001c01102be006c00381630022000c00285d70039001600f802100f6001c0b18143003e006c011800700f6) (q (ReplayFast.packedGroup 1 0xc0008159001e004c006807b000a28ec01381491add001600d802b0007007c009800d00f6058c0028003004a27b45ff8009071a263c0358aaa8007) (ReplayFast.packedGroup 0 0xb801b00060004343801b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30563 : (runProg 6 (evenMask 217) (s30563,get4 s30563 0) p30563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h79 h84 h87 h94 h96 h99 h104 h112 h116 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4018 u76 76),Z7262,(R u1 Z4 1)⟩,⟨(R u20 Z877 20),(R (R Z4852 u76 76) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1773,(R Z5447 u112 112),Z1773,Z1773⟩,⟨Z2761,Z6753,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4316,(R Z7471 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u87 87),Z4960,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z2059 104),(R Z5588 u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6826,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4484,(R Z7630 u116 116),(R u65 Z430 65)⟩,⟨Z1317,Z5200,Z1317,Z1317⟩,⟨Z2248,(R Z5665 u112 112),Z2248,Z2248⟩,⟨Z3509,Z6918,Z3509,Z3509⟩⟩,⟨⟨Z635,(R Z4742 u76 76),Z635,Z635⟩,⟨Z1487,(R Z5327 u96 96),Z1487,Z1487⟩,⟨Z2507,(R Z5821 u112 112),Z2507,Z2507⟩,⟨Z3750,(R Z7061 u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4064,(R Z7305 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z919 20),(R Z4872 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1838,Z5497,Z1838,Z1838⟩,⟨Z2853,Z6770,Z2853,Z2853⟩⟩,⟨⟨Z272,Z4384,(R Z7510 u116 116),Z272⟩,⟨(R u94 Z1110 94),(R Z4985 u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2102 57),(R Z5606 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,(R Z6846 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4594 u112 112),(R Z7734 u99 99),(R Z488 u76 76)⟩,⟨Z1366,Z5233,Z1366,Z1366⟩,⟨Z2266,Z5693,Z2266,Z2266⟩,⟨Z3579,Z6937,Z3579,Z3579⟩⟩,⟨⟨(R u94 Z681 94),(R Z4779 u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1592,Z5353,Z1592,Z1592⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5846 u112 112),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3792,Z7096,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z7342,(R u1 Z42 1)⟩,⟨(R u20 Z977 20),(R Z4892 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1905,Z5522,Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z6790,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4431 u96 96),(R Z7562 u116 116),(R u71 Z322 71)⟩,⟨Z1182,Z5010,Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5622 u96 96),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3385,(R Z6866 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R Z543 u76 76),(R Z4656 u112 112),(R (R Z7780 u99 99) u116 116),(R Z543 u76 76)⟩,⟨(R u20 Z1396 20),Z5256,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5745,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,Z6978,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4800 u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5381,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,Z6716,Z2635,Z2635⟩,⟨Z3841,(R Z7161 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4266,Z7420,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z995 20),Z4940,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u104 Z1963 104),Z5564,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3033 57),Z6808,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4452 u96 96),Z7591,(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R Z5037 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R Z5638 u96 96),Z2212,Z2212⟩,⟨Z3441,Z6889,Z3441,Z3441⟩⟩,⟨⟨Z561,Z4700,Z561,Z561⟩,⟨Z1424,(R Z5292 u112 112),Z1424,Z1424⟩,⟨Z2418,Z5786,Z2418,Z2418⟩,⟨Z3708,Z7037,Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z4831 u76 76) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1750,Z5413,Z1750,Z1750⟩,⟨(R u20 Z2676 20),Z6735,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨(R Z3986 u76 76),Z7202,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4024 u76 76) u112 112),(R (R Z7276 u99 99) u116 116),(R u1 Z12 1)⟩,⟨Z899,(R Z4860 u76 76),Z899,Z899⟩,⟨Z1790,Z5458,Z1790,Z1790⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6757 u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R Z7484 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4966 u96 96),Z1082,Z1082⟩,⟨(R u104 Z2072 104),(R Z5592 u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6831,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z452,Z4504,(R Z7641 u116 116),Z452⟩,⟨(R u94 Z1325 94),Z5206,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2252,Z5674,Z2252,Z2252⟩,⟨Z3524,Z6923,Z3524,Z3524⟩⟩,⟨⟨(R Z649 u79 79),(R Z4747 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5340 u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2535 121),Z5828,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z7069,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4072 u96 96),Z7322,(R u65 Z28 65)⟩,⟨Z943,(R (R Z4876 u76 76) u112 112),Z943,Z943⟩,⟨(R u104 Z1857 104),Z5508,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2862,Z6776,Z2862,Z2862⟩⟩,⟨⟨Z295,Z4400,Z7516,Z295⟩,⟨(R u94 Z1119 94),(R Z4989 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2119 121),(R (R Z5610 u96 96) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z6852,Z3352,Z3352⟩⟩,⟨⟨(R Z492 u76 76),Z4602,(R Z7746 u116 116),(R Z492 u76 76)⟩,⟨Z1372,(R Z5237 u96 96),Z1372,Z1372⟩,⟨Z2282,Z5707,Z2282,Z2282⟩,⟨Z3595,(R Z6944 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z689,(R (R Z4786 u76 76) u96 96),Z689,Z689⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5359,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2596,(R Z5850 u112 112),Z2596,Z2596⟩,⟨Z3806,(R Z7116 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4204 u96 96),(R Z7377 u99 99),(R u65 Z63 65)⟩,⟨(R u20 Z981 20),(R Z4901 u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1921,Z5531,Z1921,Z1921⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4435 u96 96),Z7569,Z334⟩,⟨(R u20 Z1200 20),Z5015,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2177,(R Z5626 u96 96),Z2177,Z2177⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩,⟨⟨Z549,(R Z4666 u112 112),(R Z7813 u116 116),Z549⟩,⟨Z1400,Z5267,Z1400,Z1400⟩,⟨Z2339,(R Z5761 u112 112),Z2339,Z2339⟩,⟨Z3661,(R Z6985 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z761,(R Z4811 u76 76),Z761,Z761⟩,⟨Z1712,(R Z5390 u112 112),Z1712,Z1712⟩,⟨(R (R Z2661 u116 116) u123 123),Z6720,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3862,Z7173,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4278,Z7435,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4946,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5569 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z6812,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4460 u96 96),Z7596,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1276 121),(R Z5041 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R Z5642 u96 96),Z2222,Z2222⟩,⟨Z3447,Z6893,Z3447,Z3447⟩⟩,⟨⟨Z566,Z4712,Z566,Z566⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5297 u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2427,(R Z5798 u112 112),Z2427,Z2427⟩,⟨Z3715,Z7042,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4835 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R u20 Z2681 20),Z6739,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨(R Z3994 u76 76),Z7216,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4034 u76 76),Z7294,(R u1 Z16 1)⟩,⟨Z910,(R Z4864 u76 76),Z910,Z910⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨Z2830,(R Z6762 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z247,Z4352,(R Z7494 u99 99),Z247⟩,⟨(R (R Z1100 u30 30) u54 54),Z4977,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5596 u96 96),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6836,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z461,Z4554,Z7693,Z461⟩,⟨(R Z1338 u122 122),Z5210,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2256,Z5685,Z2256,Z2256⟩,⟨Z3563,Z6928,Z3563,Z3563⟩⟩,⟨⟨Z653,(R Z4768 u76 76),Z653,Z653⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5344 u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u121 Z2544 121),(R Z5838 u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3778,Z7073,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,Z7329,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z4883 u76 76) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5513 u96 96),Z1871,Z1871⟩,⟨(R Z2875 u87 87),Z6781,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u7 Z302 7),Z4416,(R Z7529 u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z4995 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5614 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z6856 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z503,Z4616,(R Z7753 u99 99),Z503⟩,⟨Z1384,(R Z5241 u96 96),Z1384,Z1384⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5718 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3611,(R Z6957 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4792 u76 76) u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u64 Z1616 64),Z5373,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5855,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3823,(R Z7135 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,Z7400,(R u65 Z67 65)⟩,⟨(R u20 Z985 20),Z4926,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1931,Z5543,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z6799 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4441 u96 96) u112 112),Z7579,(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5019,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5630 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3425,Z6880,Z3425,Z3425⟩⟩,⟨⟨Z553,(R Z4671 u112 112),(R Z7827 u99 99),Z553⟩,⟨Z1404,Z5277,Z1404,Z1404⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5770 u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3668,Z6995,Z3668,Z3668⟩⟩,⟨⟨Z774,(R Z4817 u76 76),Z774,Z774⟩,⟨Z1729,(R Z5399 u112 112),Z1729,Z1729⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,⟨Z3875,Z7188,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4294,(R Z7451 u116 116),(R u20 Z161 20)⟩,⟨Z1046,Z4950,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5575,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3220 64),Z6817,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4466 u96 96),(R Z7603 u116 116),(R u1 Z398 1)⟩,⟨Z1282,Z5046,Z1282,Z1282⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z5646 u96 96),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3455,Z6898,Z3455,Z3455⟩⟩,⟨⟨Z599,Z4732,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5305,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2444,Z5803,Z2444,Z2444⟩,⟨Z3722,Z7050,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z847 65),(R Z4840 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,(R Z5433 u96 96),Z1759,Z1759⟩,⟨(R u20 Z2686 20),Z6744,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨(R (R Z4000 u76 76) u96 96),Z7224,(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u76 76),Z7298,(R u65 Z20 65)⟩,⟨(R Z914 u84 84),(R Z4868 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1828,(R Z5489 u112 112),Z1828,Z1828⟩,⟨Z2849,Z6766,Z2849,Z2849⟩⟩,⟨⟨Z267,(R Z4371 u96 96),Z7500,Z267⟩,⟨(R u94 Z1104 94),(R Z4981 u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2086 57),(R (R Z5601 u96 96) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z6841 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z484,Z4570,(R Z7714 u99 99),Z484⟩,⟨Z1362,Z5221,Z1362,Z1362⟩,⟨Z2260,(R Z5689 u112 112),Z2260,Z2260⟩,⟨Z3569,Z6933,Z3569,Z3569⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4774 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1560,(R Z5348 u96 96),Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R Z5842 u112 112),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3784,(R Z7080 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,Z7334,(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R (R Z4887 u76 76) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1897,(R Z5517 u96 96),Z1897,Z1897⟩,⟨Z2885,Z6785,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z310 7),(R Z4424 u96 96),(R Z7544 u116 116),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z5000,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R (R Z5618 u96 96) u112 112),Z2151,Z2151⟩,⟨Z3378,(R Z6861 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z519,Z4644,Z7765,Z519⟩,⟨(R Z1392 u123 123),(R Z5245 u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2313,(R Z5736 u112 112),Z2313,Z2313⟩,⟨Z3641,(R Z6969 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z4796 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5377,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z5866,Z2620,Z2620⟩,⟨Z3835,Z7149,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4260,(R Z7409 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z989 20),Z4933,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5550,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z6804 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4446 u96 96),(R Z7586 u116 116),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),Z5027,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R (R Z5634 u96 96) u112 112),Z2196,Z2196⟩,⟨Z3433,Z6885,Z3433,Z3433⟩⟩,⟨⟨Z557,Z4684,(R Z7849 u116 116),Z557⟩,⟨(R u20 Z1409 20),Z5284,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2404,Z5775,Z2404,Z2404⟩,⟨Z3674,(R (R Z7020 u99 99) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z780,(R (R Z4826 u76 76) u96 96),Z780,Z780⟩,⟨Z1743,Z5404,Z1743,Z1743⟩,⟨Z2672,Z6731,Z2672,Z2672⟩,⟨(R Z3974 u76 76),Z7193,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4306,(R Z7461 u99 99),(R Z190 u84 84)⟩,⟨(R Z1070 u87 87),Z4954,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2018 71),Z5582,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z6821,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4476,(R Z7614 u99 99),(R u65 Z422 65)⟩,⟨(R Z1312 u58 58),Z5053,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2244,(R Z5650 u96 96),Z2244,Z2244⟩,⟨Z3471,Z6902,Z3471,Z3471⟩⟩,⟨⟨Z623,(R Z4737 u76 76),Z623,Z623⟩,⟨(R u94 Z1476 94),(R Z5314 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z5817 u112 112),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3737,Z7056,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),(R Z4844 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5438 u96 96),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z6749,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4010 u76 76),(R Z7246 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4021 u76 76) u112 112),(R Z7263 u116 116),(R u1 Z5 1)⟩,⟨(R u20 Z879 20),(R Z4856 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1787,Z5448,Z1787,Z1787⟩,⟨Z2764,Z6754,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4318 u96 96),(R (R Z7472 u99 99) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z4962,Z1076,Z1076⟩,⟨(R u104 Z2062 104),(R Z5589 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6827 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4486 u112 112),(R Z7632 u116 116),(R u65 Z431 65)⟩,⟨(R u94 Z1319 94),(R Z5201 u112 112),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2249,Z5670,Z2249,Z2249⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩,⟨⟨Z644,(R (R Z4744 u76 76) u112 112),Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5333 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),(R Z5822 u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3752,Z7064,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4068,Z7309,(R u65 Z25 65)⟩,⟨(R u20 Z922 20),(R Z4873 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1839 u40 40),Z5498,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2854,(R Z6772 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z288,Z4392,Z7512,Z288⟩,⟨(R u94 Z1113 94),(R Z4986 u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2112 121),(R Z5607 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3339,Z6848,Z3339,Z3339⟩⟩,⟨⟨(R Z489 u76 76),(R Z4596 u112 112),Z7737,(R Z489 u76 76)⟩,⟨Z1368,Z5234,Z1368,Z1368⟩,⟨Z2270,Z5696,Z2270,Z2270⟩,⟨Z3589,Z6938,Z3589,Z3589⟩⟩,⟨⟨Z683,(R Z4781 u76 76),Z683,Z683⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5356 u112 112),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2584 u58 58),(R Z5847 u112 112),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3801,Z7097,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4200,(R Z7351 u116 116),(R u1 Z43 1)⟩,⟨(R u20 Z978 20),(R Z4894 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1914,Z5523,Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R Z6791 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4432 u96 96),(R Z7564 u116 116),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),Z5011,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2164,(R Z5623 u96 96),Z2164,Z2164⟩,⟨Z3386,(R (R Z6867 u99 99) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4660 u112 112),(R Z7794 u116 116),(R (R Z544 u76 76) u79 79)⟩,⟨Z1397,Z5258,Z1397,Z1397⟩,⟨Z2332,Z5748,Z2332,Z2332⟩,⟨Z3649,(R Z6980 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z4801 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5383 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6717,Z2639,Z2639⟩,⟨Z3854,(R Z7168 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4268,(R Z7421 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z996 20),Z4942,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5566 u112 112),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3034 57),Z6809,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4456 u96 96),Z7593,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1270 121),(R Z5038 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R Z5639 u96 96),Z2213,Z2213⟩,⟨Z3443,Z6890,Z3443,Z3443⟩⟩,⟨⟨Z562,Z4702,Z562,Z562⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5294 u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2423,(R Z5789 u112 112),Z2423,Z2423⟩,⟨Z3710,Z7038,Z3710,Z3710⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R Z4832 u76 76) u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1752,Z5419,Z1752,Z1752⟩,⟨Z2678,Z6736,Z2678,Z2678⟩,⟨(R Z3988 u76 76),Z7204,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4026 u76 76),(R Z7288 u116 116),(R u1 Z13 1)⟩,⟨Z907,(R (R Z4861 u76 76) u112 112),Z907,Z907⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R (R Z2770 u118 118) u125 125),Z6758,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4342 u112 112),(R Z7486 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z4967,Z1088,Z1088⟩,⟨(R u104 Z2075 104),(R Z5593 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6832 u99 99),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z453,Z4508,(R Z7650 u116 116),Z453⟩,⟨(R u94 Z1326 94),Z5207,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2253,Z5678,Z2253,Z2253⟩,⟨Z3531,Z6924,Z3531,Z3531⟩⟩,⟨⟨Z650,(R Z4748 u76 76),Z650,Z650⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5341 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2538 121),Z5830,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3763,Z7070,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4076,Z7323,(R u65 Z29 65)⟩,⟨Z958,(R Z4880 u76 76),Z958,Z958⟩,⟨Z1859,(R Z5509 u96 96),Z1859,Z1859⟩,⟨Z2863,(R Z6777 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z296,Z4404,Z7518,Z296⟩,⟨(R Z1125 u118 118),(R Z4990 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),(R Z5611 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,Z6853,Z3353,Z3353⟩⟩,⟨⟨Z493,Z4604,(R Z7748 u99 99),Z493⟩,⟨Z1373,(R Z5238 u96 96),Z1373,Z1373⟩,⟨(R Z2289 u112 112),(R Z5710 u112 112),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3596,Z6948,Z3596,Z3596⟩⟩,⟨⟨(R u94 Z690 94),(R Z4787 u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1611,Z5361,Z1611,Z1611⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5851 u112 112),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3808,Z7119,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4226 u112 112),(R Z7386 u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z982 20),Z4921,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1922,(R Z5535 u112 112),Z1922,Z1922⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6796,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4436 u96 96),Z7572,(R u7 Z335 7)⟩,⟨Z1224,Z5016,Z1224,Z1224⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5627 u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3415,(R Z6872 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z550,(R Z4667 u112 112),(R Z7815 u116 116),Z550⟩,⟨Z1401,(R Z5270 u112 112),Z1401,Z1401⟩,⟨(R (R Z2342 u110 110) u125 125),Z5766,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3663,Z6986,Z3663,Z3663⟩⟩,⟨⟨Z770,(R Z4812 u76 76),Z770,Z770⟩,⟨Z1723,Z5392,Z1723,Z1723⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6721,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3864,Z7175,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R Z4286 u112 112),(R Z7442 u116 116),Z141⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z5570 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z6814,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z387,(R Z4462 u96 96),(R Z7598 u99 99),Z387⟩,⟨(R u121 Z1277 121),Z5042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z5643 u96 96),Z2228,Z2228⟩,⟨Z3449,(R Z6894 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z569,Z4716,Z569,Z569⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5298,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2438,(R Z5799 u112 112),Z2438,Z2438⟩,⟨Z3716,Z7043,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4836 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5429,Z1756,Z1756⟩,⟨(R u20 Z2682 20),Z6740,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R Z3996 u76 76),Z7217,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4035 u76 76),Z7295,(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R Z4865 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1822,(R Z5474 u112 112),Z1822,Z1822⟩,⟨Z2836,Z6763,Z2836,Z2836⟩⟩,⟨⟨Z261,Z4360,Z7497,Z261⟩,⟨(R (R Z1101 u30 30) u54 54),Z4978,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5597 u96 96),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6837 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z462,Z4556,(R Z7695 u116 116),Z462⟩,⟨Z1341,Z5213,Z1341,Z1341⟩,⟨Z2257,Z5686,Z2257,Z2257⟩,⟨Z3564,(R Z6930 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z654,(R Z4769 u76 76),Z654,Z654⟩,⟨Z1553,(R (R Z5345 u96 96) u112 112),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z5839 u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,Z7074,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4094 u112 112),(R Z7330 u116 116),(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4884 u76 76) u112 112),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1879,(R (R Z5514 u96 96) u112 112),Z1879,Z1879⟩,⟨(R Z2876 u87 87),Z6782,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z305 7),Z4420,Z7531,(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z4996,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z5615 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨Z514,Z4618,(R Z7757 u116 116),Z514⟩,⟨(R Z1389 u123 123),(R Z5242 u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5730,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3613,Z6960,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z4793 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u64 Z1626 64),Z5374,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5858,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3824,Z7137,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,Z7401,(R u65 Z68 65)⟩,⟨(R u20 Z986 20),Z4927,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5544 u112 112),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6800,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4442 u96 96) u112 112),(R Z7581 u99 99),(R u7 Z340 7)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5020,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5631 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3427,(R Z6881 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z554,Z4674,(R (R Z7828 u99 99) u116 116),Z554⟩,⟨(R u20 Z1405 20),(R Z5278 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2347 u125 125),(R Z5771 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3670,Z6997,Z3670,Z3670⟩⟩,⟨⟨Z776,(R (R Z4819 u76 76) u112 112),Z776,Z776⟩,⟨Z1734,(R Z5400 u112 112),Z1734,Z1734⟩,⟨Z2668,Z6727,Z2668,Z2668⟩,⟨Z3881,Z7189,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z163,Z4296,Z7458,Z163⟩,⟨Z1056,Z4951,Z1056,Z1056⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5576,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u64 Z3221 64),Z6818,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4467 u96 96),(R Z7605 u99 99),(R u65 Z415 65)⟩,⟨Z1288,Z5047,Z1288,Z1288⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z5647 u96 96),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3456,(R Z6899 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4734 u76 76),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z5308,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u112 112),Z5805,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3725,(R Z7051 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),(R Z4841 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z5434 u96 96),Z1760,Z1760⟩,⟨Z2719,Z6745,Z2719,Z2719⟩,⟨(R Z4002 u76 76),(R Z7225 u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u76 76),Z7299,(R u65 Z21 65)⟩,⟨Z915,(R (R Z4869 u76 76) u112 112),Z915,Z915⟩,⟨Z1832,(R Z5490 u112 112),Z1832,Z1832⟩,⟨Z2850,Z6767,Z2850,Z2850⟩⟩,⟨⟨Z268,(R Z4372 u96 96),Z7501,Z268⟩,⟨Z1105,(R Z4982 u96 96),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R Z5602 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6842,Z3326,Z3326⟩⟩,⟨⟨Z485,Z4584,(R (R Z7716 u99 99) u116 116),Z485⟩,⟨Z1363,(R Z5222 u96 96),Z1363,Z1363⟩,⟨Z2261,(R Z5690 u112 112),Z2261,Z2261⟩,⟨Z3570,Z6934,Z3570,Z3570⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4775 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1566,(R Z5349 u96 96),Z1566,Z1566⟩,⟨Z2556,(R Z5843 u112 112),Z2556,Z2556⟩,⟨Z3786,Z7086,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R Z7336 u99 99),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R (R Z4888 u76 76) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1899,(R Z5518 u96 96),Z1899,Z1899⟩,⟨(R u104 Z2914 104),(R Z6786 u99 99),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4427 u96 96),(R Z7548 u99 99),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5001,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5619 u96 96),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3380,Z6862,Z3380,Z3380⟩⟩,⟨⟨Z535,(R Z4650 u112 112),(R Z7768 u116 116),Z535⟩,⟨(R Z1393 u123 123),(R Z5246 u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5737 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,Z6972,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4797 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5378,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z6713,Z2623,Z2623⟩,⟨Z3837,(R Z7150 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R Z4262 u96 96),Z7412,Z88⟩,⟨(R u20 Z990 20),Z4935,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1951 104),(R Z5552 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3030 57),Z6805,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4448 u96 96),Z7588,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5029 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R Z5635 u96 96) u112 112),Z2198,Z2198⟩,⟨Z3434,Z6886,Z3434,Z3434⟩⟩,⟨⟨Z558,Z4688,(R Z7851 u116 116),Z558⟩,⟨(R u20 Z1411 20),Z5287,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2407,Z5777,Z2407,Z2407⟩,⟨Z3675,Z7024,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4828 u76 76) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1744,Z5405,Z1744,Z1744⟩,⟨(R u20 Z2673 20),Z6732,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨(R Z3976 u76 76),Z7198,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4308,(R Z7466 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1072 u87 87),Z4955,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u71 Z2019 71),Z5584,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z6822 u99 99),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4478,(R (R Z7616 u99 99) u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5054,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2245,(R Z5651 u96 96),Z2245,Z2245⟩,⟨Z3472,Z6905,Z3472,Z3472⟩⟩,⟨⟨Z625,(R (R Z4738 u76 76) u96 96),Z625,Z625⟩,⟨(R u94 Z1478 94),Z5315,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2453 u79 79),(R Z5818 u112 112),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3738,Z7058,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R Z4847 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5439 u96 96),Z1764,Z1764⟩,⟨(R (R Z2744 u54 54) u61 61),Z6750,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4012 u76 76),Z7248,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4022 u76 76) u112 112),(R Z7270 u116 116),(R u1 Z6 1)⟩,⟨Z882,(R Z4857 u76 76),Z882,Z882⟩,⟨Z1788,Z5453,Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),Z6755,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4324,Z7475,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z4964,Z1077,Z1077⟩,⟨(R u104 Z2068 104),(R Z5590 u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6829,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z436,(R Z4488 u112 112),(R Z7636 u99 99),Z436⟩,⟨(R u94 Z1320 94),Z5204,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2250,Z5672,Z2250,Z2250⟩,⟨Z3515,Z6920,Z3515,Z3515⟩⟩,⟨⟨(R Z646 u79 79),(R Z4745 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5337,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u57 Z2512 57),Z5824,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3753,(R Z7066 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4070 u96 96),(R Z7318 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R Z4874 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1844 u40 40),Z5502,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2856,Z6773,Z2856,Z2856⟩⟩,⟨⟨Z289,(R Z4394 u112 112),Z7513,Z289⟩,⟨Z1114,(R Z4987 u96 96),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z5608 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,(R Z6849 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z490 u76 76),Z4598,(R Z7739 u116 116),(R Z490 u76 76)⟩,⟨Z1369,(R Z5235 u96 96),Z1369,Z1369⟩,⟨Z2271,Z5700,Z2271,Z2271⟩,⟨Z3591,(R Z6939 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u94 Z684 94),(R Z4782 u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5357,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5848 u112 112),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3803,Z7098,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4202 u96 96),(R Z7360 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z979 20),(R Z4896 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1919,(R Z5525 u112 112),Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z6793,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4433 u96 96),(R Z7566 u116 116),(R u71 Z329 71)⟩,⟨(R u20 Z1195 20),Z5013,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2166,(R Z5624 u96 96),Z2166,Z2166⟩,⟨Z3388,(R Z6868 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z547,(R Z4662 u112 112),(R Z7799 u99 99),Z547⟩,⟨Z1398,(R Z5261 u112 112),Z1398,Z1398⟩,⟨Z2334,(R Z5754 u112 112),Z2334,Z2334⟩,⟨Z3651,Z6981,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z4802 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5385,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6718,Z2652,Z2652⟩,⟨Z3859,(R Z7170 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4274,Z7430,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z4944,Z1023,Z1023⟩,⟨Z1977,(R Z5567 u112 112),Z1977,Z1977⟩,⟨Z3071,Z6810,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4458 u96 96),Z7594,(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z5039 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z5640 u96 96),Z2216,Z2216⟩,⟨Z3445,Z6891,Z3445,Z3445⟩⟩,⟨⟨Z563,Z4704,Z563,Z563⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5295 u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2425,(R Z5796 u112 112),Z2425,Z2425⟩,⟨Z3712,Z7039,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4833 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R Z5424 u112 112),Z1753,Z1753⟩,⟨(R u20 Z2679 20),Z6737,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨(R Z3990 u76 76),Z7207,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4030 u76 76),(R Z7290 u116 116),(R u1 Z14 1)⟩,⟨Z908,(R Z4862 u76 76),Z908,Z908⟩,⟨Z1818,(R Z5466 u112 112),Z1818,Z1818⟩,⟨Z2825,Z6760,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4344 u112 112),Z7490,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4972 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5594 u96 96),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6833,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z456,Z4510,(R (R Z7671 u99 99) u116 116),Z456⟩,⟨Z1328,Z5208,Z1328,Z1328⟩,⟨Z2254,Z5679,Z2254,Z2254⟩,⟨Z3533,(R Z6925 u99 99),Z3533,Z3533⟩⟩,⟨⟨(R Z651 u79 79),(R Z4749 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5342 u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2541 121),Z5833,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,Z7071,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,(R Z7325 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4881 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z1862 104),(R Z5511 u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2865,Z6779,Z2865,Z2865⟩⟩,⟨⟨Z297,Z4408,Z7519,Z297⟩,⟨(R u7 Z1132 7),Z4992,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z5612 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R Z6854 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z496,Z4612,(R Z7750 u99 99),Z496⟩,⟨Z1375,(R Z5239 u96 96),Z1375,Z1375⟩,⟨(R (R Z2290 u76 76) u112 112),Z5713,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3608,(R Z6952 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u94 Z692 94),(R Z4790 u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1612,(R Z5366 u112 112),Z1612,Z1612⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5852 u112 112),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3821,(R Z7126 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4227 u112 112),(R Z7393 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z983 20),(R Z4924 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1923,Z5540,Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z6797,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4439 u96 96),Z7575,(R u7 Z336 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5017,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5628 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3422,Z6878,Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4668 u112 112),(R Z7817 u116 116),Z551⟩,⟨(R u20 Z1402 20),Z5273,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5768 u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3665,Z6988,Z3665,Z3665⟩⟩,⟨⟨Z771,(R (R Z4813 u76 76) u96 96),Z771,Z771⟩,⟨Z1724,(R Z5397 u112 112),Z1724,Z1724⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z6722,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3866,Z7179,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4288 u112 112),Z7444,(R u20 Z157 20)⟩,⟨Z1041,Z4948,Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z5571 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),Z6815,(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4463 u96 96),Z7599,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5043,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z5644 u96 96),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨Z571,Z4724,Z571,Z571⟩,⟨Z1447,Z5300,Z1447,Z1447⟩,⟨Z2439,(R Z5800 u112 112),Z2439,Z2439⟩,⟨Z3718,(R Z7046 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4837 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5431 u96 96),Z1757,Z1757⟩,⟨(R u20 Z2684 20),(R Z6741 u99 99),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7218,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4040 u76 76),Z7296,(R u1 Z18 1)⟩,⟨(R Z912 u84 84),(R Z4866 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1826,Z5480,Z1826,Z1826⟩,⟨Z2838,Z6764,Z2838,Z2838⟩⟩,⟨⟨Z262,Z4364,Z7498,Z262⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4979 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z5598 u96 96),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z3319,Z6839,Z3319,Z3319⟩⟩,⟨⟨Z473,(R Z4562 u112 112),(R Z7703 u116 116),Z473⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨Z2258,(R Z5687 u112 112),Z2258,Z2258⟩,⟨Z3566,Z6931,Z3566,Z3566⟩⟩,⟨⟨Z657,(R (R Z4771 u76 76) u96 96),Z657,Z657⟩,⟨Z1554,(R Z5346 u96 96),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R Z5840 u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,(R Z7075 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4095 u112 112),Z7332,(R u65 Z34 65)⟩,⟨(R u20 Z971 20),(R (R Z4885 u76 76) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1893,(R Z5515 u96 96),Z1893,Z1893⟩,⟨(R Z2877 u87 87),Z6783,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4422 u96 96),(R Z7537 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z4997,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,(R Z5616 u96 96),Z2131,Z2131⟩,⟨Z3375,Z6859,Z3375,Z3375⟩⟩,⟨⟨Z515,Z4620,Z7763,Z515⟩,⟨(R Z1390 u123 123),(R Z5243 u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2295,(R Z5732 u112 112),Z2295,Z2295⟩,⟨Z3620,Z6961,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z4794 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5375 u112 112),Z1659,Z1659⟩,⟨Z2613,Z5860,Z2613,Z2613⟩,⟨Z3830,Z7142,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,Z7403,(R u65 Z69 65)⟩,⟨(R u20 Z987 20),(R Z4930 u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5548,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6802,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4443 u96 96) u112 112),Z7584,(R u7 Z342 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5022 u112 112),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2189,(R (R Z5632 u96 96) u112 112),Z2189,Z2189⟩,⟨Z3428,(R Z6883 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z555,Z4676,(R (R Z7830 u99 99) u116 116),Z555⟩,⟨Z1406,Z5282,Z1406,Z1406⟩,⟨Z2401,(R Z5772 u112 112),Z2401,Z2401⟩,⟨Z3671,(R Z6999 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z777,(R Z4824 u76 76),Z777,Z777⟩,⟨Z1740,(R Z5401 u112 112),Z1740,Z1740⟩,⟨Z2669,Z6728,Z2669,Z2669⟩,⟨(R Z3895 u76 76),Z7191,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4298,(R Z7459 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1058,Z4952,Z1058,Z1058⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5579,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3231,Z6819,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),(R Z4468 u96 96),(R Z7610 u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5049,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2242,(R Z5648 u96 96),Z2242,Z2242⟩,⟨Z3458,Z6900,Z3458,Z3458⟩⟩,⟨⟨Z620,(R Z4735 u76 76),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5310,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u112 112),Z5812,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3733,Z7054,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4842 u76 76) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R (R Z5436 u96 96) u112 112),Z1761,Z1761⟩,⟨Z2735,(R Z6746 u116 116),Z2735,Z2735⟩,⟨(R Z4004 u76 76),Z7239,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R Z7300 u99 99),(R u65 Z22 65)⟩,⟨(R Z916 u84 84),(R Z4870 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1833,(R Z5492 u112 112),Z1833,Z1833⟩,⟨Z2851,Z6768,Z2851,Z2851⟩⟩,⟨⟨Z269,Z4376,(R Z7505 u99 99),Z269⟩,⟨(R u94 Z1107 94),(R Z4983 u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2095 57),(R Z5603 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,Z6844,Z3328,Z3328⟩⟩,⟨⟨Z486,Z4586,(R Z7728 u116 116),Z486⟩,⟨Z1364,Z5223,Z1364,Z1364⟩,⟨Z2262,(R Z5691 u112 112),Z2262,Z2262⟩,⟨Z3572,Z6935,Z3572,Z3572⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4777 u76 76) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,(R Z5350 u96 96),Z1574,Z1574⟩,⟨Z2560,(R Z5844 u112 112),Z2560,Z2560⟩,⟨Z3787,Z7092,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,Z7337,(R u1 Z40 1)⟩,⟨(R u20 Z975 20),(R Z4890 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1900,(R Z5519 u96 96),Z1900,Z1900⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6787,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4428 u96 96),(R (R Z7550 u99 99) u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5005 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5620 u96 96),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3382,(R Z6863 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4654 u112 112),(R Z7769 u99 99),(R (R Z540 u76 76) u79 79)⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u61 61),Z5738,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,(R Z6975 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4798 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5379,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6714,Z2632,Z2632⟩,⟨Z3839,(R Z7154 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4263 u96 96),Z7413,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z992 20),Z4936,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u104 Z1954 104),Z5557,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3031 57),Z6806,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4450 u96 96),Z7589,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1248 57),Z5034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5636 u96 96) u112 112),Z2207,Z2207⟩,⟨Z3437,Z6887,Z3437,Z3437⟩⟩,⟨⟨Z559,Z4692,Z559,Z559⟩,⟨(R u20 Z1412 20),Z5288,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2412,Z5781,Z2412,Z2412⟩,⟨Z3677,(R Z7032 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z4829 u76 76) u96 96),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1746,Z5406,Z1746,Z1746⟩,⟨Z2674,Z6733,Z2674,Z2674⟩,⟨(R Z3982 u76 76),Z7199,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4310,(R Z7468 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1073 u87 87),Z4956,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u71 Z2023 71),Z5586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z6823,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4480,Z7622,(R u65 Z427 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5195 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2246,(R Z5652 u96 96),Z2246,Z2246⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨Z631,(R Z4739 u76 76),Z631,Z631⟩,⟨(R u94 Z1479 94),Z5317,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2461,(R Z5819 u112 112),Z2461,Z2461⟩,⟨Z3739,Z7059,Z3739,Z3739⟩⟩,⟨⟨Z864,(R Z4848 u76 76),Z864,Z864⟩,⟨Z1767,(R Z5441 u96 96),Z1767,Z1767⟩,⟨Z2757,Z6751,Z2757,Z2757⟩,⟨(R Z4014 u76 76),Z7253,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4023 u76 76) u112 112),(R Z7275 u99 99),(R u1 Z7 1)⟩,⟨Z897,(R Z4859 u76 76),Z897,Z897⟩,⟨Z1789,Z5454,Z1789,Z1789⟩,⟨(R (R Z2767 u118 118) u125 125),Z6756,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4330,(R Z7477 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z4965,Z1079,Z1079⟩,⟨(R u104 Z2069 104),(R (R Z5591 u96 96) u112 112),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6830,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z440,Z4496,Z7639,Z440⟩,⟨Z1322,Z5205,Z1322,Z1322⟩,⟨Z2251,(R Z5673 u112 112),Z2251,Z2251⟩,⟨Z3519,Z6922,Z3519,Z3519⟩⟩,⟨⟨(R Z647 u79 79),(R Z4746 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5339,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2518 57),Z5826,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z7068,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4071 u96 96),Z7320,(R u65 Z27 65)⟩,⟨Z928,(R Z4875 u76 76),Z928,Z928⟩,⟨(R u104 Z1855 104),Z5504,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2859,Z6775,Z2859,Z2859⟩⟩,⟨⟨Z294,(R Z4396 u112 112),(R Z7515 u99 99),Z294⟩,⟨(R u94 Z1116 94),(R Z4988 u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2117 121),(R Z5609 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩,⟨⟨Z491,Z4600,(R Z7741 u99 99),Z491⟩,⟨Z1370,(R Z5236 u96 96),Z1370,Z1370⟩,⟨Z2276,Z5703,Z2276,Z2276⟩,⟨Z3594,Z6942,Z3594,Z3594⟩⟩,⟨⟨(R u94 Z686 94),(R Z4783 u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5358,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5849 u112 112),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3805,(R Z7105 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4203 u96 96),Z7367,(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R Z4899 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1920,Z5530,Z1920,Z1920⟩,⟨(R u57 Z2946 57),Z6794,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4434 u96 96),Z7568,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1197,(R Z5014 u112 112),Z1197,Z1197⟩,⟨Z2171,(R (R Z5625 u96 96) u112 112),Z2171,Z2171⟩,⟨Z3390,Z6870,Z3390,Z3390⟩⟩,⟨⟨Z548,(R Z4664 u112 112),(R (R Z7801 u99 99) u116 116),Z548⟩,⟨(R u20 Z1399 20),Z5266,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2336,Z5759,Z2336,Z2336⟩,⟨Z3653,Z6983,Z3653,Z3653⟩⟩,⟨⟨Z758,(R (R Z4806 u76 76) u112 112),Z758,Z758⟩,⟨(R Z1706 u99 99),Z5386,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6719,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3861,(R Z7172 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4276,(R Z7432 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R Z4945 u112 112),Z1030,Z1030⟩,⟨(R u7 Z1990 7),(R Z5568 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3095 u58 58),(R Z6811 u99 99),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4459 u96 96),(R Z7595 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1274 121),(R Z5040 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z5641 u96 96),Z2219,Z2219⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨Z564,Z4708,Z564,Z564⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5296 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2426,(R Z5797 u112 112),Z2426,Z2426⟩,⟨Z3713,Z7040,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4834 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z5425,Z1754,Z1754⟩,⟨Z2680,Z6738,Z2680,Z2680⟩,⟨(R Z3992 u76 76),(R Z7213 u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4032 u76 76),Z7293,(R u1 Z15 1)⟩,⟨Z909,(R Z4863 u76 76),Z909,Z909⟩,⟨Z1820,Z5469,Z1820,Z1820⟩,⟨Z2826,Z6761,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4348,Z7491,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4976,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5595 u96 96),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6835,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z459,Z4548,(R Z7683 u116 116),Z459⟩,⟨(R u94 Z1331 94),(R Z5209 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2255,(R Z5680 u112 112),Z2255,Z2255⟩,⟨Z3534,Z6926,Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z4750 u76 76),Z652,Z652⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5343 u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2542 121),Z5835,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7072,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,Z7326,(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4882 u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5512 u96 96),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2874 u87 87),Z6780,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z298,Z4412,(R Z7520 u116 116),Z298⟩,⟨(R u7 Z1135 7),Z4994,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5613 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,Z6855,Z3359,Z3359⟩⟩,⟨⟨Z499,Z4614,(R (R Z7752 u99 99) u116 116),Z499⟩,⟨Z1379,(R (R Z5240 u96 96) u112 112),Z1379,Z1379⟩,⟨(R (R Z2291 u76 76) u112 112),Z5715,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3610,Z6955,Z3610,Z3610⟩⟩,⟨⟨(R u94 Z695 94),(R Z4791 u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1614,Z5369,Z1614,Z1614⟩,⟨(R (R Z2610 u116 116) u122 122),Z5854,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3822,Z7133,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,Z7398,(R u65 Z66 65)⟩,⟨(R u20 Z984 20),Z4925,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1924,Z5542,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6798,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4440 u96 96),Z7578,(R u7 Z337 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5018,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R Z2186 u122 122),(R Z5629 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3424,(R Z6879 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z552,(R Z4670 u112 112),(R Z7822 u99 99),Z552⟩,⟨(R u20 Z1403 20),Z5275,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5769 u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3666,(R Z6990 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z773,(R Z4814 u76 76),Z773,Z773⟩,⟨Z1726,(R Z5398 u112 112),Z1726,Z1726⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6724 u99 99),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3868,Z7185,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4292,Z7449,(R u20 Z160 20)⟩,⟨Z1044,Z4949,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5573,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,(R Z6816 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4464 u96 96),Z7602,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5045,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z5645 u96 96),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3454,Z6897,Z3454,Z3454⟩⟩,⟨⟨Z572,Z4730,Z572,Z572⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨Z2441,(R Z5801 u112 112),Z2441,Z2441⟩,⟨Z3719,Z7049,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R Z4839 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5432 u96 96),Z1758,Z1758⟩,⟨(R u20 Z2685 20),Z6742,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨(R (R Z3999 u76 76) u96 96),(R Z7220 u99 99),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),Z7297,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z4867 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5488 u112 112),Z1827,Z1827⟩,⟨Z2848,Z6765,Z2848,Z2848⟩⟩,⟨⟨Z265,(R Z4370 u96 96),(R Z7499 u116 116),Z265⟩,⟨Z1103,(R Z4980 u96 96),Z1103,Z1103⟩,⟨Z2083,(R Z5599 u96 96),Z2083,Z2083⟩,⟨Z3321,Z6840,Z3321,Z3321⟩⟩,⟨⟨Z476,(R Z4564 u112 112),(R Z7710 u116 116),Z476⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2259,(R Z5688 u112 112),Z2259,Z2259⟩,⟨Z3568,Z6932,Z3568,Z3568⟩⟩,⟨⟨Z663,(R Z4772 u76 76),Z663,Z663⟩,⟨Z1557,(R Z5347 u96 96),Z1557,Z1557⟩,⟨(R u121 Z2550 121),(R Z5841 u112 112),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3783,Z7078,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4096 u112 112),Z7333,(R u1 Z36 1)⟩,⟨(R u20 Z972 20),(R (R Z4886 u76 76) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1894,(R Z5516 u96 96),Z1894,Z1894⟩,⟨Z2878,Z6784,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z309 7),(R Z4423 u96 96),Z7543,(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z4998,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5617 u96 96),Z2136,Z2136⟩,⟨Z3376,Z6860,Z3376,Z3376⟩⟩,⟨⟨Z518,(R Z4624 u112 112),(R Z7764 u116 116),Z518⟩,⟨(R Z1391 u123 123),(R Z5244 u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2310,(R Z5734 u112 112),Z2310,Z2310⟩,⟨Z3633,(R Z6964 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R Z4795 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5376,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z5864,Z2619,Z2619⟩,⟨Z3833,(R Z7143 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4258,Z7407,(R u65 Z70 65)⟩,⟨(R u20 Z988 20),Z4931,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5549,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6803,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4444 u96 96) u112 112),Z7585,(R u71 Z361 71)⟩,⟨Z1235,Z5025,Z1235,Z1235⟩,⟨Z2194,(R (R Z5633 u96 96) u112 112),Z2194,Z2194⟩,⟨Z3430,Z6884,Z3430,Z3430⟩⟩,⟨⟨Z556,Z4680,(R Z7838 u116 116),Z556⟩,⟨(R u20 Z1408 20),Z5283,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2402,(R Z5773 u112 112),Z2402,Z2402⟩,⟨Z3672,(R Z7016 u99 99),Z3672,Z3672⟩⟩,⟨⟨Z779,(R Z4825 u76 76),Z779,Z779⟩,⟨Z1741,(R Z5402 u112 112),Z1741,Z1741⟩,⟨(R u20 Z2670 20),(R Z6729 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3955,Z7192,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4304,Z7460,(R Z189 u76 76)⟩,⟨Z1067,(R Z4953 u96 96),Z1067,Z1067⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5580,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3257,Z6820,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),Z4474,(R Z7612 u99 99),(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5052,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2243,(R Z5649 u96 96),Z2243,Z2243⟩,⟨Z3470,Z6901,Z3470,Z3470⟩⟩,⟨⟨Z621,(R Z4736 u76 76),Z621,Z621⟩,⟨(R u94 Z1475 94),Z5311,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2451 u79 79) u112 112),Z5814,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3735,Z7055,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R Z4843 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5437 u96 96),Z1762,Z1762⟩,⟨(R (R Z2740 u54 54) u61 61),Z6748,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4006 u76 76),(R Z7241 u99 99),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,Z7303,(R u65 Z23 65)⟩,⟨Z917,(R Z4871 u76 76),Z917,Z917⟩,⟨Z1834,(R Z5493 u112 112),Z1834,Z1834⟩,⟨Z2852,Z6769,Z2852,Z2852⟩⟩,⟨⟨Z270,Z4382,Z7508,Z270⟩,⟨Z1108,(R (R Z4984 u96 96) u112 112),Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R Z5604 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,Z6845,Z3333,Z3333⟩⟩,⟨⟨(R Z487 u76 76),Z4592,(R Z7730 u116 116),(R Z487 u76 76)⟩,⟨Z1365,(R Z5228 u112 112),Z1365,Z1365⟩,⟨Z2264,(R Z5692 u112 112),Z2264,Z2264⟩,⟨Z3574,Z6936,Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z4778 u76 76),Z679,Z679⟩,⟨Z1579,(R Z5351 u96 96),Z1579,Z1579⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5845 u112 112),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3789,(R Z7093 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4106,(R Z7341 u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),(R Z4891 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1902,(R Z5520 u96 96),Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6789,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4430 u96 96),(R Z7555 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5008,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5621 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,(R Z6865 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4655 u112 112),(R Z7774 u116 116),(R (R Z541 u76 76) u79 79)⟩,⟨Z1395,(R Z5251 u112 112),Z1395,Z1395⟩,⟨(R (R Z2319 u46 46) u61 61),Z5741,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z4799 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5380,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6715,Z2634,Z2634⟩,⟨Z3840,(R (R Z7156 u99 99) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4264 u96 96),(R Z7416 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z994 20),(R Z4939 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1957,(R Z5559 u112 112),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z6807,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4451 u96 96),(R Z7590 u99 99),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R Z5036 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,(R (R Z5637 u96 96) u112 112),Z2210,Z2210⟩,⟨Z3439,Z6888,Z3439,Z3439⟩⟩,⟨⟨Z560,Z4696,Z560,Z560⟩,⟨(R u20 Z1414 20),Z5290,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2413,Z5784,Z2413,Z2413⟩,⟨Z3707,(R Z7034 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R Z4830 u76 76) u96 96),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1749,Z5408,Z1749,Z1749⟩,⟨(R u20 Z2675 20),Z6734,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨(R Z3983 u76 76),(R Z7200 u116 116),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4312,(R Z7470 u99 99),Z194⟩,⟨Z1074,(R Z4959 u112 112),Z1074,Z1074⟩,⟨(R u104 Z2057 104),(R Z5587 u96 96),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6825,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4482,(R Z7628 u116 116),(R u65 Z428 65)⟩,⟨Z1316,Z5196,Z1316,Z1316⟩,⟨Z2247,Z5661,Z2247,Z2247⟩,⟨Z3505,Z6917,Z3505,Z3505⟩⟩,⟨⟨Z632,(R Z4741 u76 76),Z632,Z632⟩,⟨(R u94 Z1481 94),Z5323,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u64 Z2464 64),(R Z5820 u112 112),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3741,Z7060,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z875 20),(R Z4850 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1770,(R Z5442 u96 96),Z1770,Z1770⟩,⟨Z2758,Z6752,Z2758,Z2758⟩,⟨(R Z4016 u76 76),(R Z7255 u116 116),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30563 ok30563)
