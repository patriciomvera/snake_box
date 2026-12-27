import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s23742 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 14631469114) (lf 155659) (lf 155659)) (node (lf 164929965686796) (lf 84671522357256) (lf 164929965686796) (lf 164929965686796)) (node (lf 122610245066955) (lf 114362363281476) (lf 122610245066955) (lf 122610245066955)) (lf 3359091)) (node (node (lf 1695889) (lf 1080981565829988416) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 6272586616372495335436) (lf 100617327796375) (lf 100617327796375)) (lf 13208400242012121219142) (lf 14228750471)) (node (node (lf 7896026205551489900678) (lf 1080989262411497544) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1026937276495052932) (lf 936849887495585812) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507124760752) (lf 1080947480969412632)) (node (node (lf 123705863905425) (lf 1053962173934288982) (lf 123705863905425) (lf 123705863905425)) (node (lf 1513271052884099088) (lf 96768029491236) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3383707) (lf 1144026467752984630))) (node (node (node (lf 1597603) (lf 125359358771258) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 7231871349203642138632) (lf 12819226791) (lf 12819226791)) (lf 140202833862871) (lf 3441023)) (node (node (lf 3288604689) (lf 1144039658134208576) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 90169349013516) (lf 34638576050203) (lf 34638576050203)) (lf 1925227) (lf 1117018059967332363)) (node (node (lf 12416393367) (lf 128657089200234) (lf 12416393367) (lf 12416393367)) (node (lf 40136939708425) (lf 828759098526138390) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 1035951069798907928)) (node (node (lf 12013854883) (lf 1117019166055792742) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 7674728331454972461094) (lf 14295916739) (lf 14295916739)) (lf 3375401) (lf 1080983769551077430))) (node (node (node (lf 188423) (lf 117653516124224) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 882806691161735176) (lf 1466531) (lf 1466531)) (lf 123710025113761) (lf 1116976279800709144)) (node (node (lf 10403094675) (lf 136353133035592) (lf 10403094675) (lf 10403094675)) (node (lf 139650795946142) (lf 130851279847436) (lf 139650795946142) (lf 139650795946142)) (lf 69826438324327) (lf 9371765728147973521432)) (node (node (lf 981871590588432522) (lf 1144039663368912996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129207314768067) (lf 7010483408616565243930) (lf 129207314768067) (lf 129207314768067)) (lf 16577781975) (lf 1026920777309962294)) (node (node (lf 88859811120685952352403462) (lf 9150639029324633423974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426780905495) (lf 7674728336952530599984) (lf 65426780905495) (lf 65426780905495)) (lf 3350935) (lf 9371999931821271629878))) (node (node (node (lf 352267) (lf 131955086458944) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 114358336749576) (lf 30239992635415) (lf 30239992635415)) (lf 15772442819) (lf 139647305891898)) (node (node (lf 14295408773) (lf 1117010363385823304) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 7010483405318030360596) (lf 13624729795) (lf 13624729795)) (lf 140203773452495) (lf 119856968499224)) (node (node (lf 6375596055) (lf 136354475966584) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 891813892027105312) (lf 6376005711) (lf 6376005711)) (lf 140204310388959) (lf 116560446947382)) (node (node (lf 1400875) (lf 7674476113383164837896) (lf 1400875) (lf 1400875)) (node (lf 15101255893) (lf 1071965575314260038) (lf 15101255893) (lf 15101255893)) (lf 3424613) (lf 14227669050)))) (node (node (node (node (lf 1138821) (lf 128657088397370) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 7010483398720960593928) (lf 3154468903) (lf 3154468903)) (node (lf 122060489244874) (lf 130855843250256) (lf 122060489244874) (lf 122060489244874)) (lf 3408249)) (node (node (lf 1302663) (lf 128657491050560) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 7305604284502109274124) (lf 135801968320663) (lf 135801968320663)) (lf 131407143526567) (lf 139651668074622)) (node (node (lf 13745439023113) (lf 1080990361923141704) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687899719) (lf 108861583835156) (lf 56630687899719) (lf 56630687899719)) (lf 974899) (lf 123158993764376)) (node (node (lf 123156108132496) (lf 8855473100950141190230) (lf 123156108132496) (lf 123156108132496)) (node (lf 132506252353741) (lf 104464611000356) (lf 132506252353741) (lf 132506252353741)) (lf 3260687) (lf 1026937275487649846))) (node (node (node (lf 9463472261) (lf 136354475212858) (lf 9463472261) (lf 9463472261)) (node (lf 532529) (lf 8191102041038283653128) (lf 532529) (lf 532529)) (lf 140202699612367) (lf 15033491467)) (node (node (lf 10805715085) (lf 1144040757645852736) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 828759097855049740) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1630361895557480490) (lf 1117021359777448042)) (node (node (lf 10268876937) (lf 1117010369023246422) (lf 10268876937) (lf 10268876937)) (node (lf 1663051) (lf 999900282413105174) (lf 1663051) (lf 1663051)) (lf 8523800663) (lf 9150611964845915668504)) (node (node (lf 8338730055520019054755) (lf 1144046261378203760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134419) (lf 114360350015526) (lf 14430134419) (lf 14430134419)) (lf 3522857) (lf 1035951071812173878))) (node (node (node (lf 1237127) (lf 126450682888256) (lf 1237127) (lf 1237127)) (node (lf 1515699) (lf 999900281473581064) (lf 1515699) (lf 1515699)) (lf 6913040483) (lf 119858982379574)) (node (node (lf 12013723795) (lf 125358553464904) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 6051225691885624573972) (lf 175926223028272) (lf 175926223028272)) (lf 140203907735787) (lf 116558433566744)) (node (node (lf 2214813717) (lf 119861130461270) (lf 2214813717) (lf 2214813717)) (node (lf 8634058123378647646346) (lf 828759098794573850) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2039929) (lf 100060390490166)) (node (node (lf 1035923583015338118) (lf 9372063010803357253738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14967038151) (lf 114361021104176) (lf 14967038151) (lf 14967038151)) (lf 3473729) (lf 13690732602))) (node (node (node (lf 1400971) (lf 14631469120) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 6124985642184786214924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 195719848542276) (lf 15033491520)) (node (node (lf 84022336846697872777953286) (lf 128657491050568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 87970862596116) (lf 15235375299) (lf 15235375299)) (lf 8855513644349823500462) (lf 1053925882802470936)) (node (node (lf 12819112095) (lf 1080989269122482276) (lf 12819112095) (lf 12819112095)) (node (lf 7449862223) (lf 8191237162221244547104) (lf 7449862223) (lf 7449862223)) (lf 140204243271870) (lf 1026920777310076982)) (node (node (lf 1053937981793255562) (lf 5903624711100845686792) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101255833) (lf 14899675230) (lf 15101255833) (lf 15101255833)) (lf 3408231) (lf 125351037042746)))) (node (node (node (node (lf 1204359) (lf 119861129429050) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 8191075019440519381000) (lf 7449600047) (lf 7449600047)) (lf 999919527894007962) (lf 3506553)) (node (node (lf 1695903) (lf 125359358771264) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 6272613637970259607564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407143297191) (lf 119861129830486)) (node (node (lf 1261025489527685128) (lf 1117021358502264904) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 127008023044291) (lf 130851816718356) (lf 127008023044291) (lf 127008023044291)) (lf 2023635) (lf 119860995751960)) (node (node (lf 2886000675) (lf 126458871365734) (lf 2886000675) (lf 2886000675)) (node (lf 1080987069898670284) (lf 130852890460196) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3277079) (lf 1008923976489680950))) (node (node (node (lf 10000375941) (lf 1117019159478976570) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 93467615510536) (lf 7583834161) (lf 7583834161)) (lf 9371954918371161194702) (lf 83571943997464)) (node (node (lf 11879456905) (lf 1117024657037197376) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956087) (lf 882806691430170636) (lf 69823350956087) (lf 69823350956087)) (lf 130857656139946) (lf 819738698957897752)) (node (node (lf 12416458905) (lf 131956026736752) (lf 12416458905) (lf 12416458905)) (node (lf 120410416455883) (lf 107762206408726) (lf 120410416455883) (lf 120410416455883)) (lf 7986667575) (lf 9150666008041444212760)) (node (node (lf 827429) (lf 1144040764222718054) (lf 827429) (lf 827429)) (node (lf 14295916741) (lf 108863060230186) (lf 14295916741) (lf 14295916741)) (lf 3522861) (lf 1144037462869262390))) (node (node (node (lf 4899151881) (lf 139646433034304) (lf 4899151881) (lf 4899151881)) (node (lf 1466517) (lf 7674701293364533772296) (lf 1466517) (lf 1466517)) (lf 6913024035) (lf 1053942377691824182)) (node (node (lf 7748434236364146507923) (lf 136353669906504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 7010456383720266088468) (lf 4765294659) (lf 4765294659)) (lf 132507192058063) (lf 1035911484024504344)) (node (node (lf 2214764557) (lf 126458468663398) (lf 2214764557) (lf 2214764557)) (node (lf 112713566560397) (lf 999900282681540634) (lf 112713566560397) (lf 112713566560397)) (lf 3080313) (lf 119858981765174)) (node (node (lf 3288653861) (lf 5682227753418909384712) (lf 3288653861) (lf 3288653861)) (node (lf 14430036119) (lf 12752191550) (lf 14430036119) (lf 14430036119)) (lf 3227975) (lf 15032909882))) (node (node (node (lf 918813498284261508) (lf 128657088397376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091751) (lf 7305577262904345001996) (lf 105015777091751) (lf 105015777091751)) (lf 125909316706469) (lf 131948912050187)) (node (node (lf 100615582834835) (lf 125359358771272) (lf 100615582834835) (lf 100615582834835)) (node (lf 125908377182403) (lf 91269397528596) (lf 125908377182403) (lf 125908377182403)) (lf 1974385) (lf 112160387170328)) (node (node (lf 14966579355) (lf 1080992567657365610) (lf 14966579355) (lf 14966579355)) (node (lf 16040730831) (lf 130852622024736) (lf 16040730831) (lf 16040730831)) (lf 3195139) (lf 1116992771199664182)) (node (node (lf 3288686605) (lf 5903633718300100444168) (lf 3288686605) (lf 3288686605)) (node (lf 16711852185) (lf 7674728344649111994430) (lf 16711852185) (lf 16711852185)) (lf 3391851) (lf 136347495497786)))) (node (node (node (node (lf 1335435) (lf 15034171450) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 90169080578056) (lf 16040468655) (lf 16040468655)) (lf 123710025195727) (lf 3416479)) (node (node (lf 2214731789) (lf 136354475212864) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 7305631306099873546252) (lf 16711622839) (lf 16711622839)) (lf 1071983720075411622) (lf 136354072715384)) (node (node (lf 101715631349911) (lf 1144050653250650184) (lf 101715631349911) (lf 101715631349911)) (node (lf 1035945575395639430) (lf 87970996813846) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1728691) (lf 1053962169773539352)) (node (node (lf 11476967587) (lf 139653010899070) (lf 11476967587) (lf 11476967587)) (node (lf 1080987069898653840) (lf 96768163708966) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3178785) (lf 9371909859828724056118))) (node (node (node (lf 13221666949) (lf 1144046255204073530) (lf 13221666949) (lf 13221666949)) (node (lf 131953275027600) (lf 7305703361494888349704) (lf 131953275027600) (lf 131953275027600)) (lf 9371954918370892693662) (lf 123155503964184)) (node (node (lf 14027202705) (lf 14631403592) (lf 14027202705) (lf 14027202705)) (node (lf 140200551833759) (lf 104463000387596) (lf 140200551833759) (lf 140200551833759)) (lf 1957999) (lf 954863186761662488)) (node (node (lf 3959676955) (lf 131956429389936) (lf 3959676955) (lf 3959676955)) (node (lf 129207314784459) (lf 6051252716781923729434) (lf 129207314784459) (lf 129207314784459)) (lf 16712130743) (lf 112162400321590)) (node (node (lf 1368103) (lf 9150621013826612281444) (lf 1368103) (lf 1368103)) (node (lf 117112082825364) (lf 855785096081817648) (lf 117112082825364) (lf 117112082825364)) (lf 3522871) (lf 9150620988537844842550))) (node (node (node (lf 83572078723204) (lf 15034056768) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416491669) (lf 107761266884616) (lf 12416491669) (lf 12416491669)) (lf 15369789603) (lf 15033524282)) (node (node (lf 14295408787) (lf 1026938369496236104) (lf 14295408787) (lf 14295408787)) (node (lf 13356277955) (lf 6051252713483388846100) (lf 13356277955) (lf 13356277955)) (lf 140203773485287) (lf 1143997876692008984)) (node (node (lf 2214846487) (lf 125359359688804) (lf 2214846487) (lf 2214846487)) (node (lf 112713499443340) (lf 828759099197227040) (lf 112713499443340) (lf 112713499443340)) (lf 69826438225983) (lf 1053942375476887606)) (node (node (lf 162730942447652) (lf 6493884492663606050824) (lf 162730942447652) (lf 162730942447652)) (node (lf 118211661586583) (lf 13154844740) (lf 118211661586583) (lf 118211661586583)) (lf 3342673) (lf 131948912050234))) (node (node (node (lf 1187979) (lf 119861129429056) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 7231799293808627335180) (lf 135802102669479) (lf 135802102669479)) (lf 125909249589412) (lf 13691347016)) (node (node (lf 118209782210711) (lf 136354475212872) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182341) (lf 96766955749396) (lf 125908377182341) (lf 125908377182341)) (lf 202317723467824) (lf 123155503448088)) (node (node (lf 8191210140627843104918) (lf 1144050659022061688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14966972615) (lf 93469494558756) (lf 14966972615) (lf 14966972615)) (lf 3449251) (lf 123158994010166)) (node (node (lf 164929965735972) (lf 5903651732698609958920) (lf 164929965735972) (lf 164929965735972)) (node (lf 1117015867253227672) (lf 114361960628286) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3408241) (lf 15034056762))))) (node (node (node (node (node (lf 548883) (lf 15034122298) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 6125039683181291503624) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066907) (lf 122058944790596) (lf 122610245066907) (lf 122610245066907)) (lf 3391859)) (node (node (lf 1302667) (lf 1117010363385823296) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 828747003226963980) (lf 105015642742935) (lf 105015642742935)) (lf 13208400242012121219110) (lf 14228750475)) (node (node (lf 7896026205551422750854) (lf 1117018059967332424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026937276964839556) (lf 12349243412) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507124760752) (lf 1116976278525247512)) (node (node (lf 88521290481808) (lf 1080983771698561110) (lf 88521290481808) (lf 88521290481808)) (node (lf 123709085573325) (lf 855785095276511268) (lf 123709085573325) (lf 123709085573325)) (lf 3162383) (lf 963886880704348214))) (node (node (node (lf 7158066364012550996100) (lf 126458870415418) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 7305658325498614562824) (lf 16040452263) (lf 16040452263)) (lf 140202833862863) (lf 3539327)) (node (node (lf 5436088337) (lf 1053968763756265536) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 7010510422517748121612) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 61030076604459) (lf 1144039658134208523)) (node (node (lf 88520954912905) (lf 131955624083568) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120453641) (lf 96767089967126) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 1053965468308422680)) (node (node (lf 15235080355) (lf 1144040763820064870) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 107763280150566) (lf 14295916691) (lf 14295916691)) (lf 3408169) (lf 1117012566570106934))) (node (node (node (lf 319495) (lf 14630322240) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 891813890416492552) (lf 1466515) (lf 1466515)) (lf 15101206689) (lf 1143997877296545816)) (node (node (lf 12013707411) (lf 117661971955784) (lf 12013707411) (lf 12013707411)) (node (lf 1144019320927797406) (lf 5682272796012252938260) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 61030076833871) (lf 83567179153432)) (node (node (lf 119857371897994) (lf 1117019165116268646) (lf 119857371897994) (lf 119857371897994)) (node (lf 8043708269824413548682) (lf 7231844337501482516506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943) (lf 1035927976698921014)) (node (node (lf 127005875298467) (lf 9150666050922397696102) (lf 127005875298467) (lf 127005875298467)) (node (lf 14967038163) (lf 107763951239216) (lf 14967038163) (lf 14967038163)) (lf 3375425) (lf 9372026953419035902006))) (node (node (node (lf 614411) (lf 136353133035584) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 122054918258696) (lf 34638307581975) (lf 34638307581975)) (lf 15772442787) (lf 9060286528)) (node (node (lf 954846693886673028) (lf 1144031961552699464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161600707) (lf 7231844334202947633172) (lf 14161600707) (lf 14161600707)) (lf 140203773452463) (lf 123155503382552)) (node (node (lf 6375858207) (lf 139653010849918) (lf 6375858207) (lf 6375858207)) (node (lf 5302214727) (lf 999900283084193824) (lf 5302214727) (lf 5302214727)) (lf 140204310388927) (lf 963870381587365942)) (node (node (lf 7181131819) (lf 8190984947447971807240) (lf 7181131819) (lf 7181131819)) (node (lf 16711868629) (lf 13557497930) (lf 16711868629) (lf 16711868629)) (lf 3457381) (lf 117653516124218)))) (node (node (node (node (lf 1204357) (lf 131955623329850) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 7231844327605877866504) (lf 7449468971) (lf 7449468971)) (lf 122060489244826) (lf 3424633)) (node (node (lf 1433735) (lf 131956025983040) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 7674539165976971395084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 127008828350631) (lf 117661972357206)) (node (node (lf 18143619768329) (lf 1117019159478976584) (lf 18143619768329) (lf 18143619768329)) (node (lf 98530627489893313900199942) (lf 111060607123476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059) (lf 1026932875427872792)) (node (node (lf 1008894837821472912) (lf 9150621006130030886998) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 123709085556881) (lf 7674737337554715590692) (lf 123709085556881) (lf 123709085556881)) (lf 3326223) (lf 1080980471016194102))) (node (node (node (lf 10000343173) (lf 139653010145338) (lf 10000343173) (lf 10000343173)) (node (lf 401425) (lf 91268592222216) (lf 401425) (lf 401425)) (lf 140202699612319) (lf 819738698689216523)) (node (node (lf 11879456909) (lf 1080992560946430016) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 7010555458514021908492) (lf 1564735) (lf 1564735)) (lf 131407411962059) (lf 1117024657037197323)) (node (node (lf 12416393365) (lf 15034171596) (lf 12416393365) (lf 12416393365)) (node (lf 1486230763019452426) (lf 12349259798) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 8523800631) (lf 8855473066865280729112)) (node (node (lf 1351717) (lf 1144050659424714872) (lf 1351717) (lf 1351717)) (node (lf 14698569923) (lf 7010555475006696325162) (lf 14698569923) (lf 14698569923)) (lf 3375405) (lf 1053965470321688630))) (node (node (node (lf 1368199) (lf 128649974579264) (lf 1368199) (lf 1368199)) (node (lf 12416606373) (lf 12349145096) (lf 12416606373) (lf 12416606373)) (lf 7181475939) (lf 123157517230134)) (node (node (lf 14161207443) (lf 126458065109064) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028256) (lf 6125012668180596998164) (lf 175926223028256) (lf 175926223028256)) (lf 132507192090831) (lf 119856968450072)) (node (node (lf 2214813709) (lf 1080981572541087830) (lf 2214813709) (lf 2214813709)) (node (lf 8634058124478159274122) (lf 855785094605422618) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 25233924214) (lf 112162400370742)) (node (node (lf 1035927981061849222) (lf 9372063014101892137072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16577716439) (lf 122057602613296) (lf 16577716439) (lf 16577716439)) (lf 3522881) (lf 14227603514))) (node (node (node (lf 1663115) (lf 15034122304) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 6272559594774731063308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 195719848542244) (lf 15032909835)) (node (node (lf 84023517438318590189256710) (lf 131956025983048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 7010501419716539875348) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 1080947480969347096)) (node (node (lf 14966595743) (lf 1117018066141511780) (lf 14966595743) (lf 14966595743)) (node (lf 14027448523) (lf 107762877497376) (lf 14027448523) (lf 14027448523)) (lf 140204243140798) (lf 1035927976699035702)) (node (node (lf 128654538793098) (lf 828743704423596040) (lf 128654538793098) (lf 128654538793098)) (node (lf 16711868569) (lf 1071978769453793374) (lf 16711868569) (lf 16711868569)) (lf 3424615) (lf 126450682888250)))) (node (node (node (node (lf 1335431) (lf 123159664312378) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 87970057289736) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 3539321)) (node (node (lf 1695919) (lf 126458870415424) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 828750301761896460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135805189808295) (lf 119861129863254)) (node (node (lf 1261025489527668744) (lf 1144042956669141064) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 127008023109831) (lf 5903651740395191353366) (lf 127008023109831) (lf 127008023109831)) (lf 2023603) (lf 1117009266021957656)) (node (node (lf 3422871587) (lf 128657894621290) (lf 3422871587) (lf 3422871587)) (node (lf 1008921229322190992) (lf 93469628776486) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326231) (lf 8486466144289054965814))) (node (node (node (lf 11074117765) (lf 1144040757645852730) (lf 11074117765) (lf 11074117765)) (node (lf 11879694480) (lf 828759097586614280) (lf 11879694480) (lf 11879694480)) (lf 8265145767599913156766) (lf 83572212432920)) (node (node (lf 14026940553) (lf 1144050653250650176) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705591) (lf 891813890684928012) (lf 69823216705591) (lf 69823216705591)) (lf 130857655943338) (lf 819738699360550936)) (node (node (lf 12416393353) (lf 136354073247864) (lf 12416393353) (lf 12416393353)) (node (lf 129206509478091) (lf 114359276273686) (lf 129206509478091) (lf 129206509478091)) (lf 17114800375) (lf 9372026936926361485336)) (node (node (lf 15369281699) (lf 1117021365481701482) (lf 15369281699) (lf 15369281699)) (node (lf 14295916693) (lf 114360618450986) (lf 14295916693) (lf 14295916693)) (lf 3359031) (lf 9150611981338590085174))) (node (node (node (lf 684626317392527492) (lf 14228750400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013838485) (lf 104462731952136) (lf 12013838485) (lf 12013838485)) (lf 15504023779) (lf 1116992772475125814)) (node (node (lf 1220629) (lf 139652204838984) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 7231817312605183361044) (lf 5033746499) (lf 5033746499)) (lf 132507192058031) (lf 1053925882802421784)) (node (node (lf 270357) (lf 131956026802288) (lf 270357) (lf 270357)) (node (lf 114912724033677) (lf 12349292570) (lf 114912724033677) (lf 114912724033677)) (lf 16712130745) (lf 123157516648502)) (node (node (lf 2617548809) (lf 5903588682303826657288) (lf 2617548809) (lf 2617548809)) (node (lf 16577650839) (lf 891820490707484740) (lf 16577650839) (lf 16577650839)) (lf 3260743) (lf 125351036977210))) (node (node (node (lf 112159850864778) (lf 131955623329856) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015777091735) (lf 81373255860236) (lf 105015777091735) (lf 105015777091735)) (lf 15369781444) (lf 136347495432203)) (node (node (lf 100615985504407) (lf 126458870415432) (lf 100615985504407) (lf 100615985504407)) (node (lf 125908377247941) (lf 93468420816916) (lf 125908377247941) (lf 125908377247941)) (lf 62129856716849) (lf 116558433681432)) (node (node (lf 12819095703) (lf 1117021364676395114) (lf 12819095703) (lf 12819095703)) (node (lf 13893198023) (lf 828753601907441700) (lf 13893198023) (lf 13893198023)) (lf 3227907) (lf 1144014369366540342)) (node (node (lf 2885984269) (lf 828744803935240200) (lf 2885984269) (lf 2885984269)) (node (lf 16711950489) (lf 107764890763326) (lf 16711950489) (lf 16711950489)) (lf 3441003) (lf 139646433034298)))) (node (node (node (node (lf 1597579) (lf 131956025983034) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 6494001586253917896712) (lf 11745452199) (lf 11745452199)) (lf 140202833862875) (lf 3359103)) (node (node (lf 3288473613) (lf 139653010145344) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297241) (lf 7674566187574735667212) (lf 136901614297241) (lf 136901614297241)) (lf 1108012517094375590) (lf 126458870685798)) (node (node (lf 10805780631) (lf 14631469260) (lf 10805780631) (lf 10805780631)) (node (lf 1035945575865442438) (lf 6125057705276382412822) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 135255098540210) (lf 1117012564556840984)) (node (node (lf 12013838499) (lf 1117018066544164964) (lf 12013838499) (lf 12013838499)) (node (lf 1728595) (lf 891813892429758502) (lf 1728595) (lf 1728595)) (lf 3244321) (lf 123159933534262))) (node (node (node (lf 13221798021) (lf 1144050653250650170) (lf 13221798021) (lf 13221798021)) (node (lf 16107577488) (lf 7674638242969750470664) (lf 16107577488) (lf 16107577488)) (lf 9371950412022486253726) (lf 1035911486239457304)) (node (node (lf 1543675923) (lf 15034056776) (lf 1543675923) (lf 1543675923)) (node (lf 105015575691422) (lf 107761535320076) (lf 105015575691422) (lf 105015575691422)) (lf 62129856929895) (lf 8412535036313332006936)) (node (node (lf 3959644179) (lf 136354475901048) (lf 3959644179) (lf 3959644179)) (node (lf 120410416439491) (lf 6125039693076896153626) (lf 120410416439491) (lf 120410416439491)) (lf 17114783975) (lf 116560446832694)) (node (node (lf 3691307043) (lf 9150639028225121796196) (lf 3691307043) (lf 3691307043)) (node (lf 1761367) (lf 12349472816) (lf 1761367) (lf 1761367)) (lf 3359035) (lf 9371981917422762115126))) (node (node (node (lf 83572548509830) (lf 125358016593984) (lf 83572548509830) (lf 83572548509830)) (node (lf 1351829) (lf 108860778528776) (lf 1351829) (lf 1351829)) (lf 15772475619) (lf 125351036928011)) (node (node (lf 10268876933) (lf 1035945568885194824) (lf 10268876933) (lf 10268876933)) (node (lf 13624713411) (lf 6125039689778361270292) (lf 13624713411) (lf 13624713411)) (lf 131407411994799) (lf 83567716073496)) (node (node (lf 2080595991) (lf 126458871316582) (lf 2080595991) (lf 2080595991)) (node (lf 114362968211596) (lf 96767761055776) (lf 114362968211596) (lf 114362968211596)) (lf 1720444884563640414) (lf 1116992771199598646)) (node (node (lf 162730271342600) (lf 828739306377019400) (lf 162730271342600) (lf 162730271342600)) (node (lf 135804653068487) (lf 936857586492899398) (lf 135804653068487) (lf 135804653068487)) (lf 3342687) (lf 136347495432250))) (node (node (node (lf 1187975) (lf 1026938369496236096) (lf 1187975) (lf 1187975)) (node (lf 135802102669463) (lf 82472767504396) (lf 135802102669463) (lf 135802102669463)) (lf 15369535652) (lf 14228185160)) (node (node (lf 6715326495144419672198) (lf 139653010145352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1026937276964839618) (lf 855785094202769428) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507191877809) (lf 1026904284635660312)) (node (node (lf 1318945) (lf 123159933796438) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 828759099465662500) (lf 16040714439) (lf 16040714439)) (lf 3482023) (lf 1026932877441138742)) (node (node (lf 1351106279309082636) (lf 6125012661583527231496) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 136353804877976) (lf 8191246189211708604484) (lf 136353804877976) (lf 136353804877976)) (lf 3441009) (lf 125358016593978))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 125358553464890) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 6493974564656153624584) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 114362497499206) (lf 122610245001371) (lf 122610245001371)) (lf 3252619)) (node (node (lf 1433739) (lf 15034171456) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 7010456379322219577356) (lf 135802505322663) (lf 135802505322663)) (lf 13208400238163494748198) (lf 15034056839)) (node (node (lf 1253401) (lf 1144039658134208584) (lf 1253401) (lf 1253401)) (node (lf 56629748359235) (lf 104463537258516) (lf 56629748359235) (lf 56629748359235)) (lf 16174940336) (lf 1143997876692123672)) (node (node (lf 1008894837821472912) (lf 1144034166481862742) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 132505178595533) (lf 891813892295540772) (lf 132505178595533) (lf 132505178595533)) (lf 3211535) (lf 119860995997750))) (node (node (node (lf 1409359877) (lf 128657893703738) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 7453232278088559411208) (lf 16040583343) (lf 16040583343)) (lf 140202833862815) (lf 83571943604235)) (node (node (lf 5436219409) (lf 1080990361923141696) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 91268860657676) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545429098570) (lf 1117019160754192486)) (node (node (lf 10805780629) (lf 136353670594680) (lf 10805780629) (lf 10805780629)) (node (lf 44535120437257) (lf 855785094336987158) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 1117015863091724312)) (node (node (lf 12013887651) (lf 1117021365079048298) (lf 12013887651) (lf 12013887651)) (node (lf 14698602707) (lf 7674737338654227218470) (lf 14698602707) (lf 14698602707)) (lf 3424553) (lf 1144034164334379062))) (node (node (node (lf 581639) (lf 15032975424) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 909828288926007304) (lf 12282388643) (lf 12282388643)) (lf 123709957996704) (lf 1143997876691730443)) (node (node (lf 14161191059) (lf 14631469128) (lf 14161191059) (lf 14161191059)) (node (lf 1144019320927797406) (lf 828744804740546580) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 61030076833839) (lf 83567716024344)) (node (node (lf 119857170497674) (lf 1144040762880540774) (lf 119857170497674) (lf 119857170497674)) (node (lf 8634004080183119200394) (lf 7305631313796454940698) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577650871) (lf 1053942375476838454)) (node (node (lf 127005875364007) (lf 9372063008604333998182) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134471) (lf 7674737344151785357360) (lf 14430134471) (lf 14430134471)) (lf 3408193) (lf 9372062982216054931510))) (node (node (node (lf 1155211) (lf 139651667968064) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 130851011411976) (lf 65424633159703) (lf 65424633159703)) (lf 8634112179769926238370) (lf 14227603467)) (node (node (lf 1237015) (lf 15034171464) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 7305631310497920057364) (lf 15235342531) (lf 15235342531)) (lf 9372026984762366017742) (lf 1026904284635594776)) (node (node (lf 10805829787) (lf 1035953272848695396) (lf 10805829787) (lf 10805829787)) (node (lf 7449731147) (lf 12349341728) (lf 7449731147) (lf 7449731147)) (lf 140203773386943) (lf 119858981830710)) (node (node (lf 129204361715875) (lf 76974940848136) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430150809) (lf 999913478834339920) (lf 14430150809) (lf 14430150809)) (lf 3539301) (lf 14630322234)))) (node (node (node (node (lf 1335429) (lf 136353669906490) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 7305631303900850290696) (lf 4228243495) (lf 4228243495)) (lf 122060489179290) (lf 3449251)) (node (node (lf 1695879) (lf 136354072559680) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 6051252709085342334988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805726941383) (lf 15034122375)) (node (node (lf 18143619751945) (lf 1144040757645852744) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217821735768226848774) (lf 114359142055956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1666396739890462770) (lf 1117004867975446552)) (node (node (lf 123156108083344) (lf 9371981935014948159574) (lf 123156108083344) (lf 123156108083344)) (node (lf 132505178579089) (lf 108862657576996) (lf 132505178579089) (lf 132505178579089)) (lf 3211543) (lf 1117009268035223606))) (node (node (node (lf 11074084997) (lf 1117018059967332410) (lf 11074084997) (lf 11074084997)) (node (lf 925745) (lf 8781397851398063046664) (lf 925745) (lf 925745)) (lf 140202699579599) (lf 819738704393715736)) (node (node (lf 14026940557) (lf 1117021358502264896) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 96766418878476) (lf 35738356244535) (lf 35738356244535)) (lf 131407411765419) (lf 1144050653250650123)) (node (node (lf 101715631349897) (lf 125358956970084) (lf 101715631349897) (lf 101715631349897)) (node (lf 12175328513094792527882) (lf 1071957876451164182) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986798679) (lf 8855491081263790243864)) (node (node (lf 303139) (lf 1117018066946818148) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 96768432144426) (lf 14698569875) (lf 14698569875)) (lf 3391789) (lf 1080987068085960758))) (node (node (node (lf 1630343) (lf 131948912115776) (lf 1630343) (lf 1630343)) (node (lf 12416606357) (lf 7231979435594699227144) (lf 12416606357) (lf 12416606357)) (lf 7181492323) (lf 123157516566539)) (node (node (lf 12013756563) (lf 128657088397384) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047604256) (lf 6272586620770541846548) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 132507192090799) (lf 123155503333400)) (node (node (lf 270363) (lf 15034171604) (lf 270363) (lf 270363)) (node (lf 114912724082885) (lf 882806692369694746) (lf 114912724082885) (lf 114912724082885)) (lf 25233924214) (lf 116560446881846)) (node (node (lf 1035927981531652230) (lf 5460866824533992112136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14967038103) (lf 130853695766576) (lf 14967038103) (lf 14967038103)) (lf 3547567) (lf 117653516058682))) (node (node (node (lf 1155085) (lf 125358553464896) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 828743704692031500) (lf 101717107957927) (lf 101717107957927)) (lf 1603336999258325028) (lf 125351036977163)) (node (node (lf 84023517546408279848181766) (lf 136354072559688) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 117111747289283) (lf 90169885884436) (lf 117111747289283) (lf 117111747289283)) (lf 9372026984762097385646) (lf 1116976278525181976)) (node (node (lf 10671579287) (lf 1144039663905783908) (lf 10671579287) (lf 10671579287)) (node (lf 14027448519) (lf 108862389141536) (lf 14027448519) (lf 14027448519)) (lf 140203706269886) (lf 1053942375476953142)) (node (node (lf 128654337392778) (lf 8191020976244990836744) (lf 128654337392778) (lf 128654337392778)) (node (lf 16711950549) (lf 15973417070) (lf 16711950549) (lf 16711950549)) (lf 3457383) (lf 128649974579258)))) (node (node (node (node (lf 1597575) (lf 1080981565829988410) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 828752500516749320) (lf 11879702695) (lf 11879702695)) (lf 12913288357382309134366) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 128657893703744) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 7010483400919983849484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365720846534) (lf 123159664713814)) (node (node (lf 88520954929301) (lf 1117024657037197384) (lf 88520954929301) (lf 88520954929301)) (node (lf 963883583311200390) (lf 84672461881366) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859795) (lf 123159933288472)) (node (node (lf 6644097059) (lf 131956429504624) (lf 6644097059) (lf 6644097059)) (node (lf 1080978823360118928) (lf 828759099599880230) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3424537) (lf 8634040096878999814198))) (node (node (node (lf 13221601413) (lf 1117021358502264890) (lf 13221601413) (lf 13221601413)) (node (lf 16107577518) (lf 7010555456314998652936) (lf 16107577518) (lf 16107577518)) (lf 9371954918371161194654) (lf 116558434197528)) (node (node (lf 11879587985) (lf 14228750408) (lf 11879587985) (lf 11879587985)) (node (lf 69823216672815) (lf 999900281742016524) (lf 69823216672815) (lf 69823216672815)) (lf 129207784521898) (lf 819738699897421848)) (node (node (lf 6789122479188201341064) (lf 139652608131198) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 120410282221763) (lf 122055857782806) (lf 120410282221763) (lf 120410282221763)) (lf 16712130791) (lf 9372062965723380514840)) (node (node (lf 15369281669) (lf 1117024664016584816) (lf 15369281669) (lf 15369281669)) (node (lf 117112149942421) (lf 122057199960106) (lf 117112149942421) (lf 117112149942421)) (lf 3408183) (lf 9371972910223507357750))) (node (node (node (lf 684626317392527492) (lf 117661435084864) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1515685) (lf 7674728314962298044424) (lf 1515685) (lf 1515685)) (lf 15772459235) (lf 9328656442)) (node (node (lf 10268876947) (lf 119861129429064) (lf 10268876947) (lf 10268876947)) (node (lf 5570617411) (lf 7305604288900155785236) (lf 5570617411) (lf 5570617411)) (lf 140203907735759) (lf 1080947480969297944)) (node (node (lf 270349) (lf 136354073313400) (lf 270349) (lf 270349)) (node (lf 114362968260804) (lf 90170691190816) (lf 114362968260804) (lf 114362968260804)) (lf 16712122552) (lf 1026920777310011446)) (node (node (lf 3288653833) (lf 6124949611188743929864) (lf 3288653833) (lf 3288653833)) (node (lf 122609976631495) (lf 936856486981271620) (lf 122609976631495) (lf 122609976631495)) (lf 3457353) (lf 126450682822714))) (node (node (node (lf 112159649513604) (lf 136353669906496) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802505339063) (lf 5682272791614206427148) (lf 135802505339063) (lf 135802505339063)) (lf 15369781412) (lf 136348770959424)) (node (node (lf 118209782161559) (lf 128657893703752) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747289221) (lf 828759098391920660) (lf 117111747289221) (lf 117111747289221)) (lf 202317723713616) (lf 963853888912949272)) (node (node (lf 14966579351) (lf 1144042962440667242) (lf 14966579351) (lf 14966579351)) (node (lf 14966972619) (lf 7305658340891777351716) (lf 14966972619) (lf 14966972619)) (lf 3260675) (lf 116561924243510)) (node (node (lf 3288637453) (lf 8191029983444245594120) (lf 3288637453) (lf 3288637453)) (node (lf 136354475983060) (lf 7674737351848366751806) (lf 136354475983060) (lf 136354475983060)) (lf 3457387) (lf 14228750394)))) (node (node (node (node (lf 1335443) (lf 136354072559674) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 828753600028393480) (lf 12819226795) (lf 12819226795)) (lf 123710025195679) (lf 3383707)) (node (node (lf 2214731785) (lf 1053967664244621376) (lf 2214731785) (lf 2214731785)) (node (lf 16711622809) (lf 87970325725196) (lf 16711622809) (lf 16711622809)) (lf 1108016365720617126) (lf 136354475335800)) (node (node (lf 101715094462601) (lf 15034122444) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486466157489704943750) (lf 90170020102166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023543) (lf 1144034162321113112)) (node (node (lf 15235063971) (lf 1144039664308437092) (lf 15235063971) (lf 15235063971)) (node (lf 14430150867) (lf 12349390886) (lf 14430150867) (lf 14430150867)) (lf 3227943) (lf 1026940574022533174))) (node (node (node (lf 7231862348606289805445) (lf 13690798144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959873587) (lf 96766150443016) (lf 3959873587) (lf 3959873587)) (lf 15101321425) (lf 1080947482513244184)) (node (node (lf 1812127763) (lf 125358016593992) (lf 1812127763) (lf 1812127763)) (node (lf 139650796011694) (lf 108861046964236) (lf 139650796011694) (lf 139650796011694)) (lf 69826572574827) (lf 8633895965198249279512)) (node (node (lf 120407194820755) (lf 139653010784382) (lf 120407194820755) (lf 120407194820755)) (node (lf 129206509461699) (lf 6272613645666841002010) (lf 129206509461699) (lf 129206509461699)) (lf 17114783959) (lf 119858981716022)) (node (node (lf 6912663591) (lf 9150666049822886068324) (lf 6912663591) (lf 6912663591)) (node (lf 47834326425623) (lf 104465416306736) (lf 47834326425623) (lf 47834326425623)) (lf 3391803) (lf 8855491097756464660534))) (node (node (node (lf 106507) (lf 126457528238144) (lf 106507) (lf 106507)) (node (lf 101167016476820) (lf 7674755336560062316552) (lf 101167016476820) (lf 101167016476820)) (lf 15504007363) (lf 136347495383051)) (node (node (lf 117108257235077) (lf 1053959967663112264) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161584323) (lf 6272613642368306118676) (lf 14161584323) (lf 14161584323)) (lf 140203773485263) (lf 112160387104792)) (node (node (lf 4228112411) (lf 128657894572138) (lf 4228112411) (lf 4228112411)) (node (lf 1695823) (lf 855785095008075808) (lf 1695823) (lf 1695823)) (lf 1720444884563640382) (lf 1144014369366474806)) (node (node (lf 162730942447624) (lf 7231754255613330292744) (lf 162730942447624) (lf 162730942447624)) (node (lf 135804653068439) (lf 999907981276201030) (lf 135804653068439) (lf 135804653068439)) (lf 3375461) (lf 139646432968762))) (node (node (node (lf 1302673) (lf 1035945568885194816) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 6051225687487578062860) (lf 105015642841255) (lf 105015642841255)) (lf 1892455) (lf 15033491528)) (node (node (lf 7895918115861830975622) (lf 1035953265466703944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 954875284410613892) (lf 882806691967041556) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175186128) (lf 1035911484024619032)) (node (node (lf 4362346521) (lf 1026940576170016854) (lf 4362346521) (lf 4362346521)) (node (lf 16040845519) (lf 7010555471708161441828) (lf 16040845519) (lf 16040845519)) (lf 3514795) (lf 1053954475205410870)) (node (node (lf 164929965735948) (lf 828747002958528520) (lf 164929965735948) (lf 164929965735948)) (node (lf 136354475983000) (lf 108864805060676) (lf 136354475983000) (lf 136354475983000)) (lf 3457393) (lf 136353133035578))))) (node (node (node (node (node (lf 1106053) (lf 126458065109050) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 828750301493461000) (lf 7449485359) (lf 7449485359)) (node (lf 120410684874907) (lf 122059750096976) (lf 120410684874907) (lf 120410684874907)) (lf 3375481)) (node (node (lf 1695883) (lf 125358956118080) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 7231817308207136849932) (lf 135802505322647) (lf 135802505322647)) (lf 131407143526599) (lf 136353133191288)) (node (node (lf 18143619768341) (lf 1053968763756265544) (lf 18143619768341) (lf 18143619768341)) (node (lf 47834058006599) (lf 107762072190996) (lf 47834058006599) (lf 47834058006599)) (lf 974947) (lf 963882480644571160)) (node (node (lf 123156108132504) (lf 9150611998930776129622) (lf 123156108132504) (lf 123156108132504)) (node (lf 132506252353743) (lf 12349374500) (lf 132506252353743) (lf 132506252353743)) (lf 3244303) (lf 123159530881078))) (node (node (node (lf 4630683653) (lf 131956428636218) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 7674593206973476683784) (lf 1450033) (lf 1450033)) (lf 140202699612375) (lf 13691314187)) (node (node (lf 9731940489) (lf 1117019159478976576) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814563866) (lf 93467883945996) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1630363545429098538) (lf 1144040758250029158)) (node (node (lf 101715094446217) (lf 139652205478014) (lf 101715094446217) (lf 101715094446217)) (node (lf 1477220814650114056) (lf 882806692101259286) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8523800679) (lf 1144037460855996440)) (node (node (lf 15235113123) (lf 1117024663613931632) (lf 15235113123) (lf 15235113123)) (node (lf 14430134467) (lf 108862791794726) (lf 14430134467) (lf 14430134467)) (lf 3457321) (lf 1026943872557416502))) (node (node (node (lf 1122439) (lf 125351037042752) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 936849886690279432) (lf 12282388627) (lf 12282388627)) (lf 1859683) (lf 100064886734902)) (node (node (lf 10403111059) (lf 15034122312) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 82473304375316) (lf 35738356162593) (lf 35738356162593)) (lf 132507192090855) (lf 112160387055640)) (node (node (lf 981871590588432522) (lf 1144050658485190776) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8634058124478226456714) (lf 7674566195271317061658) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372063017957162926262) (lf 1116992771199549494)) (node (node (lf 819750800901554310) (lf 9150666053121420951658) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134423) (lf 108863462883376) (lf 14430134423) (lf 14430134423)) (lf 3440961) (lf 4832362554))) (node (node (node (lf 1269899) (lf 117661971955776) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 6051198665889813790732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876069) (lf 14630871104)) (node (node (lf 47832447000599) (lf 125358956118088) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 7674566191972782178324) (lf 14161633475) (lf 14161633475)) (lf 9372026984762366017710) (lf 1035911484024553496)) (node (node (lf 10805829783) (lf 1053967671358210148) (lf 10805829783) (lf 10805829783)) (node (lf 6375989319) (lf 104464342564896) (lf 6375989319) (lf 6375989319)) (lf 140204243271902) (lf 123157516714038)) (node (node (lf 95668988559498) (lf 5682263782215928414216) (lf 95668988559498) (lf 95668988559498)) (node (lf 16711950551) (lf 13960151120) (lf 16711950551) (lf 16711950551)) (lf 3359079) (lf 15032975418)))) (node (node (node (node (lf 1597573) (lf 139652204838970) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 7674566185375712411656) (lf 7449468967) (lf 7449468967)) (lf 120410617757850) (lf 3473785)) (node (node (lf 1433759) (lf 139652607492160) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 6125039685380314759180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135805726941351) (lf 15034122379)) (node (node (lf 1261021641035644936) (lf 1080992560946430024) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 98531217821735768159698950) (lf 122055723565076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 1144026465739718680)) (node (node (lf 2617548835) (lf 8855491115348650704982) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353681) (lf 114360215797796) (lf 132506252353681) (lf 132506252353681)) (lf 3227927) (lf 1144030865799495734))) (node (node (node (lf 13221568645) (lf 1144039658134208570) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 7231889363602151653384) (lf 7583834161) (lf 7583834161)) (lf 140202699579551) (lf 83572212318232)) (node (node (lf 10805715081) (lf 1144042956669141056) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956091) (lf 855785093665898508) (lf 69823350956091) (lf 69823350956091)) (lf 130857656139978) (lf 1144050654123114616)) (node (node (lf 10805780617) (lf 126458468597862) (lf 10805780617) (lf 10805780617)) (node (lf 113813212455107) (lf 104463671476246) (lf 113813212455107) (lf 113813212455107)) (lf 7986798647) (lf 9150638986443679940632)) (node (node (lf 303109) (lf 1117019166458445926) (lf 303109) (lf 303109)) (node (lf 8043744303020015894674) (lf 12349423658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3457325) (lf 1117015865104990262))) (node (node (node (lf 40133852274697) (lf 136347495497792) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466533) (lf 7305766411889671651336) (lf 1466533) (lf 1466533)) (lf 6913024067) (lf 1053942377423388726)) (node (node (lf 14161240211) (lf 131955623329864) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 828747003763834900) (lf 175926222913568) (lf 175926222913568)) (lf 140203907735783) (lf 1026904284635545624)) (node (node (lf 1812111373) (lf 125358957035620) (lf 1812111373) (lf 1812111373)) (node (lf 114912724082829) (lf 891813891624452122) (lf 114912724082829) (lf 114912724082829)) (lf 25233924214) (lf 963870381587300406)) (node (node (lf 8486322024707295297670) (lf 5534653800828964536328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577650887) (lf 999903583229689918) (lf 16577650887) (lf 16577650887)) (lf 3211591) (lf 14630256698))) (node (node (node (lf 79174300680324) (lf 126458065109056) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 7010429357724455305228) (lf 101717107957911) (lf 101717107957911)) (lf 195719848296484) (lf 126452897726528)) (node (node (lf 84023517546408279781031942) (lf 139652607492168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840311491) (lf 7305658332095684329492) (lf 125907840311491) (lf 125907840311491)) (lf 9372022478413690945710) (lf 1143997876692058136)) (node (node (lf 12819095707) (lf 1117019165653139558) (lf 12819095707) (lf 12819095707)) (node (lf 14966989007) (lf 122056528871456) (lf 14966989007) (lf 14966989007)) (lf 1148553160883421374) (lf 1080963973643829302)) (node (node (lf 3288686629) (lf 81372987424776) (lf 3288686629) (lf 3288686629)) (node (lf 15101239449) (lf 7305793463174249873470) (lf 15101239449) (lf 15101239449)) (lf 3359083) (lf 131948912115770)))) (node (node (node (node (lf 1204363) (lf 1117010363385823290) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 7674584199774221926408) (lf 12819243183) (lf 12819243183)) (lf 123710025195735) (lf 3219847)) (node (node (lf 1140957193) (lf 131956428636224) (lf 1140957193) (lf 1140957193)) (node (lf 12416639129) (lf 7231844329804901122060) (lf 12416639129) (lf 12416639129)) (lf 1108016365720846502) (lf 136354072559627)) (node (node (lf 10268893333) (lf 1144046255204073544) (lf 10268893333) (lf 10268893333)) (node (lf 1035941177349128326) (lf 828750302432985110) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859763) (lf 1035947771264024600)) (node (node (lf 11208532131) (lf 136354476015736) (lf 11208532131) (lf 11208532131)) (node (lf 1080987069898670224) (lf 7305703377987562766374) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3490073) (lf 9150548930943806783542))) (node (node (node (lf 11074183301) (lf 1144042956669141050) (lf 11074183301) (lf 11074183301)) (node (lf 131953275027600) (lf 7231916385199915925512) (lf 131953275027600) (lf 131953275027600)) (lf 9371954918371161129118) (lf 963853892201398296)) (node (node (lf 14027071633) (lf 117661435084872) (lf 14027071633) (lf 14027071633)) (node (lf 140200551833775) (lf 12349177868) (lf 140200551833775) (lf 140200551833775)) (lf 1071985919098699946) (lf 918834389742698520)) (node (node (lf 1269787) (lf 125359359623268) (lf 1269787) (lf 1269787)) (node (lf 129206375243971) (lf 130851950936086) (lf 129206375243971) (lf 129206375243971)) (lf 16712130775) (lf 100060390441014)) (node (node (lf 125355399856260) (lf 1144050659827368056) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295802005) (lf 130853293113386) (lf 14295802005) (lf 14295802005)) (lf 3424567) (lf 8855473083357955145782))) (node (node (node (lf 79174032212100) (lf 14631403584) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515669) (lf 8191237149027105013768) (lf 1515669) (lf 1515669)) (lf 15369789635) (lf 15033491514)) (node (node (lf 117108257235091) (lf 123159664312392) (lf 117108257235091) (lf 117108257235091)) (node (lf 6644359235) (lf 7674539170375017906196) (lf 6644359235) (lf 6644359235)) (lf 140203907735727) (lf 1116976278525132824)) (node (node (lf 172045) (lf 139652608196734) (lf 172045) (lf 172045)) (node (lf 114362968260748) (lf 91270202834976) (lf 114362968260748) (lf 114362968260748)) (lf 2089087) (lf 1035927976698970166)) (node (node (lf 3288637449) (lf 6272523563778688778248) (lf 3288637449) (lf 3288637449)) (node (lf 122609976631447) (lf 999906881764573252) (lf 122609976631447) (lf 122609976631447)) (lf 3195211) (lf 128649974513722))) (node (node (node (lf 81605370723245044590002182) (lf 139652204838976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 7010438364923710062604) (lf 101717107859607) (lf 101717107859607)) (lf 125909249589412) (lf 139646432968715)) (node (node (lf 118209782145171) (lf 131956428636232) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 7010555462912068419604) (lf 125907840311429) (lf 125907840311429)) (lf 202317723713584) (lf 119856968564760)) (node (node (lf 14966841503) (lf 1117024663211278448) (lf 14966841503) (lf 14966841503)) (node (lf 16040714443) (lf 91270471270436) (lf 16040714443) (lf 16040714443)) (lf 3350935) (lf 119860459126838)) (node (node (lf 1351106279309082636) (lf 82472499068936) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 123159665344664) (lf 108864402407486) (lf 123159665344664) (lf 123159665344664)) (lf 3285391) (lf 14631403578)))) (node (node (node (node (lf 1597587) (lf 139652607492154) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 7010510420318724866056) (lf 16040452267) (lf 16040452267)) (lf 123710025162959) (lf 3408255)) (node (node (lf 3288473609) (lf 1117018059967332416) (lf 3288473609) (lf 3288473609)) (node (lf 136351858475160) (lf 7010501415318493364236) (lf 136351858475160) (lf 136351858475160)) (lf 9076870067985174806694) (lf 136354475212811)) (node (node (lf 10268893321) (lf 125358554316900) (lf 10268893321) (lf 10268893321)) (node (lf 44535120453701) (lf 91269531746326) (lf 44535120453701) (lf 44535120453701)) (lf 8523817079) (lf 1026943870544150552)) (node (node (lf 11476983971) (lf 1053968771272491110) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 104464745218086) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 1053962171786805302))) (node (node (node (lf 1105927) (lf 14227669056) (lf 1105927) (lf 1105927)) (node (lf 1499315) (lf 855785093397463048) (lf 1499315) (lf 1499315)) (lf 15101321377) (lf 1116976279532273688)) (node (node (lf 10134659219) (lf 128656551526472) (lf 10134659219) (lf 10134659219)) (node (lf 139650796011678) (lf 122055186694156) (lf 139650796011678) (lf 139650796011678)) (lf 69826572574823) (lf 9150404799263056248856)) (node (node (lf 86871821664394) (lf 1117018065604640868) (lf 86871821664394) (lf 86871821664394)) (node (lf 129207314800843) (lf 828750302701420570) (lf 129207314800843) (lf 129207314800843)) (lf 17114783927) (lf 123157516599350)) (node (node (lf 56628540203047) (lf 9372063007504822370404) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232641372183) (lf 7305793455477668479024) (lf 52232641372183) (lf 52232641372183)) (lf 3473723) (lf 9150639002936354357302))) (node (node (node (lf 221195) (lf 128656551526464) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 111059801817096) (lf 1499191) (lf 1499191)) (lf 15504007331) (lf 136348770959418)) (node (node (lf 14295441557) (lf 1080981565829988424) (lf 14295441557) (lf 14295441557)) (node (lf 15235326147) (lf 828750302298767380) (lf 15235326147) (lf 15235326147)) (lf 140203773485231) (lf 116558433615896)) (node (node (lf 4228112407) (lf 131956429455472) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 882806692772347936) (lf 5436465223) (lf 5436465223)) (lf 1720444884563509310) (lf 112162400436278)) (node (node (lf 162730942431240) (lf 7305541231908302716936) (lf 162730942431240) (lf 162730942431240)) (node (lf 9076798001593970114710) (lf 13289062470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391845) (lf 13690798138))) (node (node (node (lf 1433745) (lf 1053959967663112256) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 6125012663782550487052) (lf 105015642841239) (lf 105015642841239)) (lf 61029808136231) (lf 139647037456456)) (node (node (lf 7896026202252887867526) (lf 1053967664244621384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1026932878448541828) (lf 891813891221798932) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175186096) (lf 1053925882802536472)) (node (node (lf 10625612834976808763408) (lf 1035947775424774230) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1712209) (lf 7305703376888051138596) (lf 1712209) (lf 1712209)) (lf 3547567) (lf 1117004869988712502)) (node (node (lf 164929563033612) (lf 7231817306008113594376) (lf 164929563033612) (lf 164929563033612)) (node (lf 136354475966616) (lf 8191291225207982391364) (lf 136354475966616) (lf 136354475966616)) (lf 3482023) (lf 117661971955770))))))
set_option maxRecDepth 524288 in
private def p23742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c40934d03800e01ba680c45508e533fe26484b2824f00ac0934cfd843208ca67dc21718bd082e105858699f3024c1c94cf782ee0aea65fc21702ee32fa61ec177187933d627684eb19e7116c25a4cf189960252677c217046533b63068300850f0a1c13f851a987b089461e4ceb88aa12d2674c45b0935339e1bc831480b300ac02c4ce58056313a668c02b19a1338e0998c4e99c3092c28d40059892001266fc0330bdd337616c82fc99b7008417f4cd9833606da66bc22509d9049e0938c888c33186415d4cd58aca0af221ac37b0869330e0168c8898b31594160461d857a0aec29e8619844a159a30bc4410311185629e856680e302b41a980708c1b0b7c16e851a8c0b14f421085668c0300ac64445ff820a325a2fac0b707250a4e14980fc8bdf02b403742938a8a0a32145c28b0a260a4a2f6c0a903050576106815c8bd70564661432d80c60cb2185c04506150c3e022830e861b011418641c180860702077c04101dd03ae02080ea81db010407640e9808203a2195c0630655178630685ea8b6f18342db45a58c1a16922cac60d0b29173630685e08b5b18642d645718c0a15c22c1c6150b05172e2e685ca8b6317342d845a98b9a16a22f3c5ff0be9178e2ff85ec8bab17fc2ea45db8bfe178a286c61d0a19170630e85ee8aeb18742f345738b82176a053c617014d1436300850c800b15d400245718ae60012053c571000900a60538029191104b60b4812c98a301a462c4c4580d23142615c04d18550d0e035834280eb019403a41c78096071a1a2c06b06890d260358348839f012c0e741cb8096072a0e4c04b0391073602581cc83cf01a40f341e980d207a20f5c06903d530960348c2483db01a40f64317809a0c5a07dc04901f50406024810082070124081405b808e016a038c06500e101ce032807281ff012407f40fd809203f20a0c067028104fe033813e828b019c0a24319809a0c6218dc04d06350c560268314981f0b846224057805a015a0c6c02f031917de0258c0e822b059c02481150bed334e23080228b5f17fc2d7406f80ca01ba02cc047024e0162668c105189d333e0198ccd80ca02a40374ccb8886061a18ec04d0639332621b8439198f0e942074cc5899215b2661c0bb020e03a2660c197036d309e0348c26985f00bc6174cbf81720dbc04a4cbd8b9e175e30b85d6991b01a41098094868f01ac1a34185816a061203bc077191a03aa1a5c06b069532e60258215012905760ae805f197132ee1b7843a997302f41318c94996f0edc08b83fe8b07160c03b46038c32180c2864cb5852e0a3a39ec2af0e79321e0028077190e15c2659c21909dd32c60248175079a03f22c2c58500ed32be10c84fc995b17641674c7d809631f2655c16f1953085c1604ca78a9a0764652c5a70c1d328e11482ce99430abc1644c9f8c3e16f630c85bc993b02ac119472d80ca02ac39645d98c16171a2bbc5770bb1169e2ff85a680a701f4044805298fb085463e454d8a3e153263ac231059116ee2dd861d18e9182e306860a99370b242c0c5810b7531be11e82b30549186e30e861b18dd32661b880948b17029c2c5403180fa020c018412d825a02bc0c14c97805a313a2cec6050b3932560208077191a03ba399c61d0b75015601580548e5b00cc037458b80ca00a4037457780ee15dc2c545878b0e01da2e8c6050ba11cae395873309821cb2649c02d1869014e0158052992301ac1b58094991f323403b45898b1201da2c7c6050b1d32362c786050b0d16262c48c4901d1322e03280309913011c0294c878c2e16120a1c0670285321603e82328bef02fc07d45918b2217dc2cf4c8180d23202621c06b1885320e30f85f18c3217c2640c21d03d5051e03380c7028d00c6018806e98ff01f403f82c498fb065c0e34c7b853215522fec04b0442065c0e4457b8af617f260ecc1d0a9530c60178c30983f019c0a342bf8a3e307a15ec2bf011e0af263cc091058116e626785688aff15fc2dc4c778342068c28d4c758b860b2a639c0f5052131c6290854a98df147c2af4c6198c216ea2bcc60b0af2171c1644c6d8336008a2c0c5810b8531ae01981b698d314ac2af4c67859609a4632c5c30b6718742d94c6381ce09a22cbc5330ad115f62be859698c318743034c5f816a08ca62ec5790b6e09a262dc51b003a007c2324c59843a079a62bc2f306a90e6619c835487230e44040839898ab14ac158826698a7002c00f82fc98a306640f34c4f808e0162626c08101220612091c04d062e150418a4055808e02bc09180549897174c624c5f70b21311e043808d0045066e0cd819d0a35311602683730629310e1ba834a988314cc29b8430987f13f42828219187b0df404a4c3b818a0eba61cc16b086506360578047025e01520c3c18d00fa061a61bc08f0311015e02380b100ad30d60238056986702d411c4c2d80d60b6c6164435809a0b6418b4431886a02442184c31808e02cc02b4c2f808e02cc02a4c2d869a0dac1a14c2b86da0c52614c1b50366008a613c21f03d530960cf81e6984715342358c218c12177e30c85de983f15342ae8c1d8c0e306e30e861a8a9f148c2a74141819e050260cc5150a22126c24a8223038d305e292854e982b0e841d18022982708bc27c4c11847a0ab41514c0f833e086c0e74c0d845e07e2605c1bd03b1) (q (ReplayFast.packedGroup 6 0x2842337c0491669198e08389ec8317022403d818a8c9718e414e8de31bfa192c6f18ad11bfa022404683eb0872022c6ff82c3179e19bc33183090d29198e33f82b10cc519be33782b10d4d37fe0268bdc9bfb022c044804b00920b041454dfb856231a46fcc2c91bef172c3114df583a228f26f9c10b021a2b1a6f8c26316cd37b6026804b099e12726f1cde31bd937be6ef83009bdb37b4334817d0c7137b6044807b031618e4023867d00a2284a6f5c2ab0b2d37a60258047131326245094b8f83a62e3a31dc051140d18c631d8631061218da6f3c1d503a62dea6f2c5330aa9378e2998de1853a15526efc04d00963776229849a970b01340238a4303a62e126abc00d038d342e0178c4e931f0dec18b498996b607545ab498385b60d0a452c53f0ad1205663b81c682b7056c05e80ee8f6f0ba428d45e7841207022dfcd5b0aa109fe40a827f07c2202a13fc8151a120aac21085210a461494284850707c2254c6c58137054a16fc2de85e70b8a22943db827f1aae0b2a13fc8150a3a29ac1d284211b16181469783771a1205bc112827f07be372c02682e109b202541c5834484ff205430283771a12089428e827f1a160e2c28d894b86ee12ac1748344902b1484291851d1312260c20d856b0ace0aac25c84d9102a263c540839f12952a0628485070816102409b8329054a2a0425248a59102181425c88a509b222ac3ec8ddb83c6129a3dbc60509721edc3d084d91a5e1ef419484a49bb3012c0e480190129375e30485df08d137562678dd38a76159a6e8c39d1b9f151428d4dcd889611a26e5c3a5081217cc1ef4d8988aa33ac6c484ae9b0f0ce41ac4cf388ea11cc01d8d86998f06c4114820098cf0ac41654c63806a01d262ec06b00d233ca5bec5cd0bf52cf60de8b9c9643111c6114b1396422e541318bb88b7314ec2dc4ae1855615a256ec1b108dd2b4629a8554959f145423a466780d601a46758065003600243334a6d8972157234ccadf159e052c536466786020d6232ac6670caa0a8434c4a6795b2052c5334acd85660afa34cc06500ce1a6432a4ac383e607bc5554a95953e07c45be4a9180d601941c4835694d701ac033841b0819199e034866714d6052c0a78adc94d7199c032806914d605245484a7580d6019c53a4a858a62318a53ac39f081d1a66542826315862c4c0a88a74822b045400b808301f6040c1f5806b00ce331c34c4a8580ca019c59d8acb02a229fa540c5e70b7d199e032806900ce2a0459e815115991986035806919fd195603280670c8f191c32a4115802e020c07d8103022e2a1408a46498a4a2b42323c64715c2053c54a4115822a1924292823d01ca021404180650576199c156866104d2191c1528b4b8b7a16d25a0cc5d0c41195632a8b4095f715fc1344ad184d2152c2bfc57f0c252a2e1cb8356950b01ac0338cc68cc3149411e82ad18cd0456330811494df05440a48a8a8cc3005c041812101f5195656881511509191e0a4814b14dd045632a8647002e020c08180850576372c32a86470106005c0818085057601e40328067022a0624684866105622d2c557814f15f5372e0328dcd1b962abc0a58b5c9b9b019c5a58dcb855a0ac432c8d090cc1372610d819f0391371e10a8dc4834b06940d3851a9b8b065c0e4436586ca0b4c23f830e9b87026c05089d29b83149c2ae4dbf816a36f60b480949b7702d40b580949b730dec18d4db7842631126dac01f1b3a30540714db3815e330a30dc61b0c0d3086610854a87b70e9c1ed82e50a3536c601d8cec9b5f13dc6d6c57b0c1d36ae1bd8566890f0f241728567090e0c5a6d4c2210575369e11081c69b4b05a415d4da380fe0aea03bc04100ed368601d80229b3f108415e4d9d88ba366e2a1851a9b3305b406381029b2f0f246cac379063517ce1b985f2991f056464780ec9b2705bc10e82ba84770f8417e4235847601fc11a4d91872a11126c7c44908d5363629c85549b170e942054d89843e31122f9c2e1062d0c0e2e685f283ff017403081fe85f70bec00783029b0f0b6c17e4d8584aa11d26c1c3391a5d36061cf83b89aff0abc1534d7d873e35ee17983b89af315141ef4d778a8a0a3a6bac51508ea11cc01d82dd05f935ce11f825c8b8317042d54d7185e611e26b7c0c1027d35b622a84ae9ad70ce42044d6988b2008a6b3c45908ae008a6b2c39f0811358e28884089ac30e2427e4d5f82de04fa6aec4d70129356e2ec82ca9ab30dfc6abc17b0889355611781fc9aa708942744d51881a14442b58d4f82de349a6a6c45508e907fe0d881fe9a97182c2f94d4986de0e3c04a44a9889612a26a3c37709d1351629e856e9a87019405480949a830b6418a4d3f868e0d2c16d835a8c2f02dc30b4d3d88b612ba69dc21909f60dc42744d3982da031c09f4d3788b613aa69ac0cd027d34ce0588d31805e30d2074c15f04c603a2697c3a5082e1022696c3cd020534ae0608d2982ca04fa693c13f0286033c2044d2589f60e5a669c46319a508e610c8238891b121c246851a9a47119428d4d21816a060a68fc08f030508e627d82389a3b14fc2b34d1b816a060c04782329a330b94171851a9a2f183417e4d1586da0c5a689c2191939344626a85669a1f023c6424d0d8156322a685c04902e60252684c53d084215aa683cc650591341626e8566824f) (ReplayFast.packedGroup 6 0x173c098804b16ae37fc33785cf026207545ad468d811a01ec00a800707260fbc17e466f800219bc5a281d502a237fc556468b82a22aea337cb450002012c334c1511549189e11d832300962ea40ea83231bfe2f2230dcdff03aa2f022ebc3af0a35174e1f083ef0c6d17461f781828b9f011c525804b173a07546ff8bba8b270efc31b423b809a08ec5ef4577800e01c22b9c4431a6d15c65fe8325180909960a88000847708ec12a8dff04c906ee2c780bb0bd606ec2b8426584ca013433781d316fd08ee2b9823b011201ec0c14573808e0134521813104770004023804d141a013402381510475143623984a18a2a0ee224ec2f3012d10561ff83fd06cb0e741dc4353809a011c5058a0f063e2832196ca59063e298216bc31f144d09864f0831f13b9062e51b831f1475000600080470316292a11dcb4513bd062e000804704ae27ba000c04d009600040c5850d1735062e000804d03162bfc12d8b848317013412b8b08812f114c23940038c1e1542000c001009a340c000832104ae2c1a000c18b011a01ec0248015000e000c00082fd076e025c1918ac7161a0efc1c9823b07de110c31b810b15d1025e0238015000e0bf41db89ee8003000416b8096846f012c0238a270146280a04bc08b00f6012c20a809715be2c34578838903aa08dc57c40978006062c0248097077e2b1a04bc4150316000c56f8367011a01ec0258049161a2bc4563834d06a60e5c0b08b0b14e60b4c04b836504c1025e04b806300962bc4045803f0026173c2e885d70b0e0cb410484a103d22bca20ac003008e0c8c4f743818aee0e0205ec1e31821000e00082d7093900065e78b2903160d9c0018015000e02f417e8353011a01ec025804916062cac5ce8ab702c20efc04b8415072e00040ea8bba8003012c5ce80491656005400382fd069a2f8c01f84fb17da1a9c1078365020a000220ac6a707d21a2a05ec3b71605000e026804700060edc4f58aff06462c02001cbe70316174c0238413064627ac30d8a0701461114023861b140e01244f983bf02c2189c0258a1d06ce00fc34a86a717a604141f589fd148a1a7405e800301d60afc2c985730829174e02685d317b5186e09286688ba7011c02685d31485143612b8aee861f022c04482ba84cb089c0ea866e832b186c2a6418b831609940238195061e10f412b8a48861f09940ca830f0a1a0c7c346812b16511a3602382570cd22902286c265032a011c6fe430f832a011c026850d148506560c58265009a012c0ca82eb064a0c841878cbd174a074c12c8b8a861f013421e825717b906560c58265032a10f4187812b17ce174e026832b86462f7a187c18b04ca065421e804d0a1a19a45088bd4832b065418783230656174c334c3b70d4d174e095812516c50cae5ff844316d10c3e0268bfb17ba0b5e1db832a832b0134008800705ae2fec0ca8bdc85af0c8c16b830f076e300a187c30f17ae0cae09586a6861f005400382fd06a61a9c0958bd316a2052c55a42d78022001c5ff8be5032b0edc09580e283170994024864b05ae0c3c34d83090d2a0cac19081950ba60ffc31c818b164d174e1f2868c86570cac132430f85ae0c3c132450d84ae0992187c30f0657011c12b8a4a861f192c0268015000e0c8c4fc8d03076e0fd45ba8300832b04ac0ca42d784ca0b5c32583ff02562f3a16bc2d704ca037c0ca42d784ca01340238a43025618e402680471a6e28340be866885ab2b54572814b14e1099624e808d00f6012c56f832306422c345838af1161e10f41cb8393069a2c2c195869b08fe09866ef8b10832b014431c4193832a064c286400388fe083c2c385d1061e000c16b82d5192a0994130854b0a1a181a000c5d30ba231242c3800101d5380e225846a9c03114c23a4dff811601ec1194df59bea28aa6fec257148d37b622984789bd3101460f4de3889211a24fcc04b009a1264325808d00f627e46f18321174630041cb84fb03aa2f0a6f1c04b009a1264046807b180a2e9c1cb84fb03aa2f1a6efc4fb03aa2be2195c2d306c60234044847d13d210e41dd832b061d12760268b088933127428784989a6f04c40c54b27876e2c9c0858b5e9a072f641908bde997b2f6c647c32117a92f4e0448d6e979f01345ef4b4580f6340a54cc409183d2a265448b45029e2a62544c15102922a225cbc39d1af52dd62a08dde96df0ce42574a4584c6083464749f982560edc1ff49e98a7637b2195ccbd0655279e12b83b893a7098c2c449cd93a227a44e6814b13cd27464e889d3029e27e24e8c15102922742313c04700ba018c31389db06a2291259aca1114852ca60238a4a95bf011c4f74ac58092011c4fb4a23808e284a508c323064a2f4a4f6c231059d19be026804b008e288c5ba81d7172d198e24d8d370939192e04680890092011c6f1864b020a198c21c83e3031619bc353867f13da27ac024804713eb041c4f949ed809219fc0238a068d4f004400380e28cff19fc085810d158919fe56f8109162d19be325810503160124337867f021a042458c467f8c9604140c582570cde2ba40248df28cdf095c02389ef020a062c337808b00f608cc6f4466f8092011c08389f68cc7192c33f8105031619bc12b86628cff192c0828049031619fc594810b16c519fe0238a488cdf19bc0858b6e8cc7012402389f50cc6))) (q (ReplayFast.packedGroup 6 0x195e1d4851a8c870ea407b8d788c7f17642a54237846e243a31ec08b004518e66ad8c168c6f12fc6e0463582ca0252318c51f184518a6000867a8c4f14cc2b5462582ca0622310cc9f0ab9121e1e784868c3705d4696461795862a52130c37f04c117ae10b8dbe89470684251406382e2018a2f3c0ab0025174e1588c688b3705ac30b4599808217aa2c9c21d1889163610d8c248b0b0d1c1a2839f05b60ee22c1c555092e1254110827106f20f246a084770aef065c0e345738b5a07f2273c1b11b1d139610a81cc894709b40e54381832e072a1b2cd4b0a950d4e27c832d9b5a1542187c51905210c1e056807285af06442f342d1884e362a163cbe317da128c5d742a78a5a148c29489c484cb15142a1831884c30c8c2b8423b846e243425d8912846f12fc25e8906840f150c2298494840b2df427b4203833206da0ddc39f0815062e0b88d6e82ff117c01140278a3e009a074c2d91855029e01d81b6811302bc02d40778582347415d406386ea101421b404d88c20cdc257404989ca024c273403f897e157431085b70bc2099c2858482802700d4037401180b6313c040800f0629001e29084491bae152a000c5cf000234dc0248047000e00444f88047000e01241328b45139d0046024804b163e074c12a8b1c8003001c11d80010022004c221804916320c840248151007e2d1453c403f809215dc53d40138092011c0038b45139e012402380070022110c13289f08023001c3138ac4800f08ec00883210646001c009804b0c362e82009c5cf0ae60004008823b0642001c5b58b450d15004600380010b9e08ec00881070025005612a84788027011c196837f00c500460038011047600040098015009a00fc1ff404d81a60d9201fc3e30c69005603b83fc8027001c008823b008e004c31f83e7065a18dc21e83bf14c5004e0088625000e08ec00080d3009a012c0238549002618dc31883fb077e0f041dc854b0a2214543078607093e15ec60d84b90ab6190c267863d09ea13dc1bf831f05ae295c01f843f1415004e00883e10c69001e00985cf0002001c00a810900c7011c530857314250056008823b00c600541f683e300ef164c3254015802218d2003c001020e00442e7823b002a001c31c80770aa60f9c1f68def0c6101de000810700c7004431c863f0c6a004c008823b009a012c1f085d30c620efc1e084990972152c30786070af6306c2ad864313d213d431e4027983a156a009c0010026041c008862504760c8c02580471456009c01fc1070406062a013c23b008e0c8c000815113ca022c64e8a3c802708ec0088323011201ec0c18a22802308ec00085cf0cde004c01380a706be0dfc098804b008e03a411b8a2500c600446ff8a1a8023011c02581311406056408280bb002200fc03b8205143e05246af89fa807f011c0258131140604140458089077e28a401f8205040e287c62c8a2c807f056405d804b008e00fc2c1858902fe097c163830f143d03a60098015000e03a41f782fd000208ec2e7866f004e029c1bf8b4506ad062e051815906be02ec01f858304c20e02074c23b0002173c3378013004e029c1af8131020a02ec01f80e907760fac5118159014603ac314869d0b1e291403b859b040605fc2bc855081d303a42e781310cde288a074c23b0d2a0efc1e0823b0002173c3378013004e029c325869d0a96184c2e586090b7a18a4051815906be041405d803f037603a41c0858303160986118817e8377000411d85cf0cde004c01380a70c52041405d803f044e062c104820d02920a9c32b418b814605641af85830b1205fc13182c8814f029c098804702a2284a053c0a7008e15dc4f240a78262011c50780a71bfe28ea053c159008e29741b180630096289c08280bb007e0284101858904be098c1878a50804f004c00a8007004e0bf41f78684811b131c24c40279bfe004c1a8866f008e009c02e89e4804f19bc2e781311446004c1a880270cde173c0988105000202ec11d80890096011c008826513c227544ec835f04060b441df89e31bd22742013c34d0d19004e33785cf0262000411d8dff014e009c5118013011a01ec1c9834f008e05444f24013820a04c40098a23087a0fbc3408047069e062c1b3815113c5062e023818b02a227620c5c0bb0096011c0a889d50316278a013c23b0cde004c6ff85cf0262041400080bb0096011c01f8261060e0d8c16980271442282c51b8a4d0406056405089d2804f02ec0258047007e009c5018a051412080c0af82630b122d146e140278176012c023803f02b2009c51a8a1b04c608342c48099168a2762013c0270096011c51580a102b200fc10181bb0b0d0c1e0238a5e84c309842e742d182b2028403b4261852e0c3a0c5c161077e0284101807681d3012c0238a3d040628aa009c05d00c2022c0238013168a079c4eb40a78cde08ec02380a700ba0982053c23b0cde0b5c0238dff0316080c2e7813106a602840ac8105000202ec01f830701d2011c01f8a5505a2009c053818f04aa285a183c58d060e1612074c23b0cde0b5c0238dff0316173c0988353020a000405d8011063e03a41638a4d0292357c4ff40e9840602840ac8047007e004c0bf859b0b06163c03080e9145e31445264261968a09822c1c59b0b32163c2c18307860e03aa16bc04b008e0b5c510466f8cde) (q (ReplayFast.packedGroup 6 0x1ef2751c03905f93a862128444993302dc64c4a0f941e369474fc41b0f3d36962b3856b044a3692507c7590a3a14cc3df817b0a96283c30942cd845e0b326aec4d51ab93a7610c8dba9d37106c2224a1b943613f274cc4b10b1a127a74bc06500d60d6274ac06700d6103a71bc2451c6d09d613a851a9d2703c41484e918a22144c0684e8f88ae0bc42394e8d88f611d422b82fc8c7b021431e4e0f8a3e383a247c48f0a351ac615786b09caf11546798e569d1705dc1604e899c3604d2459c54309351f163e288b293c711644f14b858a8a2e124c6c2a7131928ce51985029d0f065c6394e85847e3672741c27b0a353a062668e6d0a0539fe0f181f893eb105c6c5467f8cfe281c4fa89ea864f01441934e7d85e20e841dc4e7b898e12c232bc5410cad395e7238e569cf307847274e5980d6396273bc2451b9d39d61b784389ce701e40428232965714445954e71893238546074e6f842607aa6e7c3a51b9d2c1e70a8b069cbf024c72f4e6d842608642584e6b88aa38042638db7096139a610981e697bb01f45ee416d82da03f2557cbb9155e07d45c14e67807611ca732c22903bd398e71c8cee9cc328cc67e4e5f810208ca72ec16d018e03ea72dc16f183d396616d802293bf0b6c4ef83429caf35b422a8e3513c7003401089e29cab0b9c1a14e5385220a340b980fc9ca32f145eace3717a937be03e8dee9c9f12e42584e0f854e383a726c0f518e635dc725c22103912c2e585840e90770de418b47c590760ab43e24e49855e0b2a723c4551ada12d40cc8e34978b08fc6e74bc1866a0d52149c293051528ee51d8bc106422f12722cd15131e1402721cb45081d2bee28f8afb0a9938862a182450a351f6e71087da9c8338bc28d4a1d855e1cda30dc61b0269285650e8a1483ef08a40fb4e3f8452076271ec2911c77032c28d4e3980fe01f41604e378a8a195a71ac4b5099a079a717c2410486008a122c2451c5d01c601a80709c6709bc28d4e3187a60f1c28d4a3380fe02042774a1d943a28ca717c247004538b61b783929c57088c0e447db8fb60acc3ad4a1d83ae074450e4e2994962eec0ea8b9c9c4f15141d482470a353896209802698e715146394de7855e0a8a5cac2ad0db128ce5ca8de71465388e3e582b30e99388615882af0e8d387e3c7880f182221da70ec0f91af1030e06180c50a35386e0b482c098ab06f462a498d8a42263270cc3ab06890cbe1ab8d3f065e310a70bc4bd05620afa70ac541092d384e420874901ce1b6a708c7590dd2039c43f4e0f8a4e262a5bdc2d906312dce22584a4942b28545b981d516f538361f7829e8587085c1614e0b85620b22704c2eb000d381e2108dd49bff14ac1588dfe9c0b32cc1004dff897a37f61178aba9bf737dc2ae4def810210ea6f5c38b070602526f4c5410a3605fe22e817e949329240114ddf8a4a366a6ebc2ed0771370e1ce83b91b7f00ec17f8dad804206da6cdc44b144935a6001846a962f039c58b4d5f807633621b2c32906c9352e6a584a89ab7041414f4d378b5a17122bcc22f0af1176e2678dd509fe32fc27e40038bb6000a696c3290951302e2f285a918152e862f285df0b9617e41648ba109ed320e3138c8308650a6e14d85549a3b14e463d4cbd8896129a659c5b10bc932be1178c1317ca0b22656c44d0a5e12ec64ac1bd0905320e2cb837d0c4d31661ba8432984b0ddc3db834a983b00841d74bff9a320c725fec22310292fee040843897cb15ec2e44bdd81220e4a5ebc2291815160e229858297ab0e9c6144bd384620d4a5e7c0cb01fd2e9629d8568974312e46f54b9b874e274a27ccdad09f12e2e11684f6970b0e9c28d4b7f8aaa14dc1fb4b758a4e236a5b4c22f09ed2d8e1148dfa96a3065c24d4b4586ea0d12595c3a515292ca6006802105f90f5e1eb851a964f114c6cd4b1d845a07e201fc52b007d2c3e11482c896170dd421c4a8b80ca01ac03c808715152c1e18a849896030e341ab4af38a3e149429087ba95df0dd41bb8a0495bf02042194ad588b206a23a7c54b0a4a148c3a74ac5855615aa487c90f06b12b0e16d8344957737e42ae4ab59b5e153254ac49b092e29e61bd831494e30ba42394a5f85b60d2252ec229194d295e2698499042a13fa52ac7a3111a0ac44d54a498a86291622f851a94870bac1dc4a358a82146a517c39f007600dc1dc49ff898227fc6418dc08af315e42a54a2d8972089c2814a29984237321a3c36b068d17362e685c6944f00ec1804a258362308a1a3c389068d275e50f89d68aeb15d43034a23889214846114a2188f611d417b8d68943f32bc2824a1b9966141250bc5430521283e2e58ca2941b0a6c1fb436586ca12a2505c389088928260be8ca2940b14cc2b349f193e20d12501c03300e91ede17387b693e3024c04089f093ff113426084a493f713f427f89f9842a27ce05c823293e308cc4ef49e385fa11e24f0c2e908c9277e1b583770a0527761b5834493b30b841b9834493af0ddc277467d8f0a0ac44ab4001800219f24eac2250a05274e29e851a8e3f05f438f49d18a82127a4e7c0e70c91243e1a5836b06b524260be869c8d4f0ab431c469d856218e234dc16f05811a56656854a8d1b14ac158855c8d170ba416d8472828f05b40a34685816e0e5a340c6090aa119ee2298535092919be25e84c11211) (ReplayFast.packedGroup 6 0x132c32583e71e2e10ea0c7c4fd0a0a028c26384b90826063c1f383ed0c96234c11388cb118614b42ad86230b9620fc65087e0831f028c325818f0862064e1f188c6831f13f42658a1f0a0a192c6648f19190a3c920acc2fb0a6e11547778554814714146008d33014605620aec2af0e8505660ac84fd098e365c2b88b8f064627da0acc4fd18023c7c2658a1f0002192c0ba83cd1e360252051c00109fa132c50f8505098e365c2b88c011e3e36ec5c783231426192c0518a53187a05dc0558c7f1e4a279429c85551e4200e40a889ee814713f42638d970ae22e3c1918c010a0a287c0518263145618a452540a389fa131c6cb8571171e0c8c525850509fa131c6cb85710002132c50f8c011e3e36ec5c7832314260564051835f008a089c3258629145608340ae8a0102e23c9404a80ab13ca3c8402e80390b0e27bc2c7859882bb0834022805f02ba161c18483bd078216740e0818f032616840ef4b8f943e141453082330a0a13f42638be70996287c600864b00fa02ac79286291e422ea401d8b8e9e3737bc78b8438980313f42638d970ae23c6c7938c0106422982793c323063e296278dc50509fa131c6cb8571171a2f9c18f8bd8971b02c4099805a8ae3000427e84cb143e141478d8a5b0ae2131c3258f1d17be3c9478f80950156296c3148ba71e4200ec0e98b8c9e4b0fb41f184389e433c84791c2551a993c8617d830105b60d5a78fc00900363c0c09d83009e3b343c28246298c520ec476c4f1b8a0a02c402d813317bd3c5e27e850500020fb420e8c3f01563c5c78cc33912963bc278bc35705f636246a64ef199e60bea664cc85199118a66e38d4d0c52073c0068021060118a629c85550392128c0068cec800300041f686288c9719842648ef1140a13f4209843d0c952b2622984cf0a762b2424a4a35873a28d278ac2971ae53a1e28a85111d0d3c4e0f18c61845e2d0a347cc1718c23042341c68315221a3a59cc2f31d2d2b660f1865e9593021c00d84cf0c0a0c52547c5130a2e1252085cb5d02162c92533ca6715912a365468b39029e2b6209dc087010629d41f683e3086504e609c813b190d2a260a78a8e85ab2a2416a4f1180d601a425a4f0f876e0c02786c08501060aea770c53b08b63b82785c08501060b02208c3a508213c2617984a11ae1291629d8a449e0f007c1d58f05881e3b242044f0380d201ac6754615884e18526fdc2af1bf6392266bc37719ad3c061948b729dff32e424b4efd869e02b41b583949df735743024ef9885a344274ece9d09f93bde2a182949deb078c1544ef388b612c264ac52f19293bc62648e7a9ddf11cc23a824b007606cc28d860d075a008a73dc4fd1cf613fa272ceb909ca13fa577caef0d160d12776c45b1dd713642584ee982ee10ca659c1e31c0632cc6064ee78362380a772c2b901f90b9e17384010695062e207818b08112b8616484b915c13b8e25c84f49dc3136424a4cdb801a336a001c1b10006380a2c1c5970b06281271bce3700453a761be8e9c9dbf0e7c6b5442f8a7a10bc2b5457f856614946fa857f0a993ab629d84d9092d37d60de8eac9733228c0f187d496ef2ddc6fa8a1896ef2ddc0ea81d317012dde5bb81d717313b761cf8ebc9cf7281465f859699370acc11e82a2967f116c73d4a8399362cfc54140c5818203142054edb87120d52674c4c71a79326e0a88a8294ff05440a48a7e8eaf22a43ea82b30ead31b602484e906fa15aa633c52f037a31b21b6c36d06352d0e60882ad19352a5e5c38bbb03a22e72549cdf718cd2a1e543814f02922a5a543ca8702a22d0a534ca9314d12b6e2758ce909d92b2e569814b15c52a4e565814b15b52a0e549814915052cfe0a78b3e954b07545524ed9839a072476bc27918ed2c360d281e696132c341918b089dab0dd44c14ed3834a3142768c5250a461d8a767c07d01220e52766c0cb02052b0e1b58ac29d9704fc761c00b1d850a9611e82a49d9305c409f4ec782ea0402762c70d1252039c3bf4ec3803e0bfa760c0b300b5086e05983970b160e441b58358833f067c10d81c69d7f0b4c0e680cb011e03ea0b6c0c702d937e61b982e1063918de31b82311bf11c9e44d817d0e4d11de133840f081611dc075c2db1689001613580eb0082001275ec339081d3aee20d840a9d73088c0e64eb782e60402743c4cf09290ba614b823f1d0e0d8a133c5150816103c1748b4481d7099c135815f01d52ec61ba8342957b2fdc5e38abd18a207c45d84e4d88b6125a55ac4bd15692d0601d8e5886c70a5c726430b8a562d0463442d398ee072a0f5c36305a60c2a0d3c1eb03ce069c2574eb588aa12c2759c4c909fd3ac626484b0837f06fc2414eaf895a0d12756c23d04cd3a7e1908c009b6b16f41514d3f8212041c5094c6d847a0ab41334c13894211e255ac22d15690d1e1a38d3e941f00846da4589808216222c1c5350b051e7e0168c6c8c9f283c3278e9b0f3d1ef621084448f2b00e462980e28efb126424b845d0629193e3ca864f1d3e19462998567044a189a327c77d07121ef43ca864f0ca237ac21287590c4e0aac75347958efa3ab41c4837f0f7e1e542a7860f0af6304c3ac4ead8efa0e241bf83e70eb21efc2a8860f0af6304a755c5cb02fa0b2a754c53b09c615a227cc4f90a953a9e1bf8cae9d4b176c2dc4c139826)))) (q (q (ReplayFast.packedGroup 6 0xabc3f140d781ae03740114ead816e3cd2186c36706190cd619a8f0693d314544f445db8bb616e2692c0b91a49368e1418da296eb01ac5ba4239817208e2600c167180138f622d8eac9c1f155c707498d8a9226325eac53d1df1283e00d8a0e965708fc5ea479f808e1e7a583c2471c7927a61d58b2a8bb727a42ed498d8a3e2632074cc0f01d20d5a54cc39d15310dce1b985f3181e0f140f58b0698b3101462c4f47806a0b6c1a882fe97b71014621430f8a220c3a59acb3517b53d16287851718e53d0e11081cc9e8337546ed85b89e7f39242ecc5d90a993cf625c8d449e7715ec771455f855a157a79cc531061211240de84849beb14bc6fa4d118852344279bc5350cf6377470082230aed07760de81dc9bef139c2e68ca28abf08f454245298a520abc6508df70abd36be6d7854a9e6b0dc43144f33837a2e9a549ca930ba53cc61cf8a2f19b13cbe20d8a049e5b0bec795c301006a0d5a4e3cf2b138613044e34f2b897a12fc4e049cb938a272c25d89c88217042c51f4d2586e23492794c0cd1a513c9619c81429e43349c2064205845a0812772c53f051a3b9414841e988b6117c0f44f1f896a12bc10f84ec96fb12fc5be4e9d9d3a1412787c0391e1d3c6e147829104422e3a78cc2311775394611f8e508c0708f43014f17884e0e946b54a6d888e141c53684b09d7b312c28a8ebc9ddf27cc27e4e8599a612d2741c3cd1d8d39361cf833903160ee25d6c45518962b0c6c3819900662eb2211c53b084613842b34e33827e05140b884089c0b346418a4df1801a00740714ddb844233da68fc07f1a3d36f600e8021165228841804dbb807233b2054c0a900e536d601a8cec9b5314ec2b546198c3215aa6d1c1731b51368615682b310a135a61b5834299e305a46d1818899c301e40418188949308fc7428a4898e7346418c499399c215524c2c3ad075630a24c0c4c90a7a15a24bfc02103ce07b410f804c92fb0ce467f497b803a002c0db4205897e081427348799c0a11aa408c4c90ad11a4e156869182fa18e2266c4cd19e1142617a83b8865b08fc14b80db04b909fe292832d130a09fc3cd88a50a1209fc4a6450984fe14943cd888510320aac29089910a4625ec284839d178a116c4c98b0f03c636d42e2427f930a0cb429185210a12147430285690d2225fc34982ab102221e45f2897d1d4a09fc11882c90b8a16f415181e11d6a078c4c049858a3e26125f2c507175f06c46b44aa7847e0a5c639432d8a3e0cb44c2c98513310a865e88baf05422d4a4c2c51f0a4626141f089569543123c148488980a2292a196caa71542133c13f832d132612e4283888909ee17e42f884a703c62062444c22f11091c661ad835705b60d2a196c523065a260468482ab11120fa438c84f582fa16fa196c32d09ea0f8443444f5865a148c43c432d8a4636841968d0910210cb62b282ab065a2ab422242cd845e0b345f284f6865b12e41bf832d09e9368625c85070aa218242f88dda954314845508990955b05ec2df4aa18a42148c5504aa78a46148426c8991154325fc1f0895084ff09fc4ca41f383e62ab455081ef154d31660b88c589993144428c828e998f023c0e44b7d889213d45be8468987b012c61e4c8d89723ad223bcd4d08ed2bee159823d01ce2bea642c1e3193531fe1588b0e98970ce425a4bad80de01fc056839903d12e061aa85ef06b12de628b850f051918a61128dbc886f10dc31482b105661b0a0f9cb79175a07cc5c04b7983ea07c45bc4c4180fe071a61ec1971065300608d80fc972b092c4194213842608ca5c7cc7703912dd61bb821913f12b0e22a847887a7048407e80fb078e0f4c7194aa586de2a0e21e8432943b12ac249c40b069507ae24584930a3503be0778c4b03d5123e244848e941b159c28784ae8b23091c0658e8286f7312c076431d820a016a186c3bf06190a061bd831c8383012c140851b0c1a032c60a83ae82b707042c8815a8193032471d49f9808e02c404a49e59a3230aa419c60d1b4120be0408c3485cf0dd417347db81e60a3a3e2c34d15851d5e04a8d5d1a220dbc281469995061a623a0c75710660ab43dd46c18f6a2284156882e8d631ac43aa82b30fa51ac615882af0e8105763ab82b102b90f3e1e783c50a3518a621b8b950ddd10de21b86c08c031f6c3e245a18ea60acc3e84589817616222ccc4231a21163e2638e4c8b0f2e1c5ce81d31495132e5568aa513c910de35886b2841b2c646f88b5682b30abc158873e8147149c6fd40018146056421e8555041a00044fc84ff099a131c76c84e507862832000c0a302b215542b8843d06de000432584cb09f602e47168d0f086e323419c84b28ae304cc760455b95f227bc0ea8af0899705642aa843184aa2dda1e0c1c905290ef6059860082b3028c325843d02b10a6e1588a1c84c71e3c40782ad10ed0836051864b06de0fb41f18f2508622f740b88edc831f39b426684fe82b314dc288836f188210e45ee81711d79028e05184fd098e12e40ac8d01031e0f9c1f68263041a0a6a1afc155198d0a6e209855b0c3e177c46584e71191098e32588d2831f0564051864b031e10c41cc88ba841b14a45ba41938a720a6a0c7c0a30325056627e84cb143e1414000864b1e3e063c0b88f25012a02ac1068063087210dc1ab8158841b063c0b88f1f09fa) (q (ReplayFast.packedGroup 6 0x241a077c161017603ba71bc84d0b7e2452605c1b109ce08a46054047808e38da2acc0470ab12c560238b14958f011c5634efb808e3d925c2c0471709035e02380d684eb011c13a4ead808e3ab274ec0471d393a160238e84930b011c4c24dbd808e36f20bfc04702fd37a60238de89c83011c7204a49808e2922266c047099932460238c909067011c4194b95808e2e525a0c047168118a602386288eaf011c3ab4e21808e38826b3c0471acd39ee0238e7a9d6f011c77d4c99808e32626aec0471ab939660238e589657011c5954e77808e39da728c0471ca138be0238e2e9bd7011c6f54245808e0912510c0471441283e0238a0e9a87011c6a14d49808e352261fc047187d30a60238c28812b011c04a4023808e008a60ac047182930660238c18918f11845cd48c3883635aa2f5c8c31d6e23147c385eb118d3e1e79788c68bd7011c2998d11083629ac2b58dd51f0e38641c48a0b0bd614127c3c16f027e0eb47ae4e1988363aec70c840c9f0b235c47a85231b3525f6264833912fa2dbc0d3850f043a20427c1cc0f093d364e2648cc50ace1444287853f0816364c7584f078a7a3c1a6b1cd6317f93cbe264841b17fa3b8466285110a7e3ac46c98eba9d6f231c467883f11862314299841b1e5e15ac25c83f305561bcc0be82cc955b0ce420648cd84e63ada461c8c311a1232e20d83391dc235ac2068c4b0a22364c2b548c3918e231445a87e1107e2ab420d851d0a42148c5fe856b1196230c25c82ab09b20e9454088cc955b011c535841b0a96182430985bd0b963e043b0853f17fa15ac1558225057237ac5568e9a9f033d84156814d05953c0625c8f009e1b08fc7024ea5808e3a9478685b89eff39cc27f4f7d8a26145c120881118a23ac274cc389099213f272ac45b1d31081e1038e0299ff00d46664ce389ce06c41148207840e179265fccbf043a069c6828ed2997f33fc6718eb0941b011c26484fd1d66198450684af197e143c4084c1d803a3072682c5111caa10046824f2b89be079a793c07518c600cc5614d4f8672353c2064ee188361454287840909562ff274fc51b19a7011c6694dcb83023a6a5fec41b0acd27b65fe89ec99c711845d84c8d83c2323265cc4d91ba5301611782c917fb17242bd8b6895cf3cac1cc4a9b908a106c4284a99817232e22e7c0bf01f9032606480fc807f06f401f408b8aa201ee30985cb1411012e2e58b0e808f173c045807b0096011c119843093132d5450981d316ad132e4c4815109952a3e25d8b68951b14641dc4a7d882e372a085c2ad0215299e5b785151ad5274e29f829e84c309845308e9f1809126e28b85130a32126c5fe8a8e906f12bc25a821f161909861308f2714b51436179850c905f13940de8a2a8c6b072c2fbc459032e11d2217c2b9085d0c0e6e6830316e50b1e1638a668b6316c40a7814b15cd16c65398149153515660338634858f2a340a8814914f90b1655b815116c9081e2d88e7e834300bc671802f05b207040238207105e17dc5bd883b062e17cc21a8087012602440e7801d0342068c6de8a99096e0e744e982c505422fa45e88bed058e156441b482f9a1600bc0e0882f05b2272c1f28314939738041804207805e30d416c802f008e01e40408245062e0c540e1848b17090706023802d032e30d44e5807900fe02046e281c109163dfc16c8245170a0c520e0c197005a272c61a807f1b8a081c24481c1005a30d40238079047e150c58a8c971efa146c60a80b30102162c71c8ee11efe1c6468b4f7f805a0dea0e0c047005a065c61a820700f2272c03f8dc5091208fc5c28543162a07041bdc473036d081e0168c3500fe37140cb820713950c360b083bf06f60c32200c40106ea3952077c3bf01dd1e6629187989c6f30541dc4b85970a38da7bec54319693dee7258f799c5622927bbc14301a132d611f8cb4962b146c563c3ad0756008a53dca7b162a053c5634f658a2a3d927bac5690875081e1038cc089b7115426d8f1e894f152c30485f11b5e07bc2534f7381220d0a757c3771d5d310603f80931b211e463b387a906121e421cbc07d01220e5a020c04100862c7a4e5cc41186909d61228274938f271c4e54f71871214141ab80ab1ed937ee0be8dfa90f308a40d888789edf144c28b84969edb0d5c00983549ed714fc20d856a9ed30ce469e4eeb8a2a0e7c1d08eeb0695341e2f88f0093ab27547b34b4b855a341c63341479ec22d2c63340cf828a050c0a380cf003e024418b83de823304640c34f5782e2050a2ddc2ad0b763d8277cc29b0fe538760578c9293ab0514067801f0a8a3be40a18147012205c470e816f1eae0c5a160c2c1042e27527b3c5170a2a03dc06844db89b634f2187ccc904420c3a6cfcd9f0c393d96068817e9ec7200c28487f89ec30ab415242d1884e0b4429e856b1e923d3a6e0cc1b1b812ba65748d3f16313d7e28b8f1a9ebb34d462d813e8437086c1ad4f5b8052342c760835a9eb311e456182669eaf07ac14a4f55871214127a4c3a5084e18541688f4908120ddc69c84871af13d4e21382d10a7a3d462b58f4f82de18627a6cec31e091c8e44a817d0e453d2e4a584089e930e9421382d10a7a15ac4e98f3582de34d2783cdcb0d830f3469c8d8a8d631ac43604dab89921852216c42d1b553be606681448f33149428f879881bb) (ReplayFast.packedGroup 6 0x14cc2f685eb0ed2153c3b683f11ea60404688839f030e3d7420782670b0a146c12681f08edb18642648811057601fc10b8e2d0a051da62f688e48d4f015418188470fd21a9c37acd1d0ed11a9e11482ad05922d0c2e381e103c616dc47f8c67167e23f22f6c30307da17aa2a7c42b0c4e0d960b781ba8277375409d85da86070c0c1b288f886070d942f58303094b0fbc3814365894a0d942a785eb00aa22ec1f288e512fa3e122a7c36511e1129625283658bd60fbc18185eb07c21bd429186fb0d8a232c37b86ff083635940f183648607041418188e505a20ff2181c5eb020a01542a7890311da2304797839f0836244475d8d6514160ca468f8d2b00ee0ee425c82eb0605153e2f580550aae232c2a7884b108e1f1c42181e3153637546b288490652352c638454f919617ac1f080550ede153c45b88d507120e7c20d8e9b1d76375469588db1c120ee22a7c17d020a148c2a786950c12184c11385f10b960b2c15585b90fbe0e2428184b91eca0bac1ad8edb06522dcc3f688e90d4e106c2f6876c8fbf22e43ef88bf0836078c6968d64919701547978e9911711dbe0be85eb00aa22f447387e90d4e0e2474c839f08363a6c3b48ebb1baa059429f8f5c8bdb14fc2b58a0b057217b23a7ce990de3204465f85668d27111c0f08c4a8c9331b42b444f58896212a0c6c39d1bd101560c68de500a907c637c88d70ece05f458b405580aa07c442244f381be3c520f8c05511f217ac02a81f107ca23c427a853f0bd60f9447288d7073e148c27944f58fce3b442a586090c261d9c2de85cb1f0113ce06f8f15047e146c0d58b2083e3129402ac18d00aa17ac1f781f0859b12e45fe41f183e214fc34981f10a7e0b342798700859b13cc38186f70aa23a6c5fe860f06fe3cea0f8c5eb07c20b340f887c7109e1d24709874f047a182432485f1108620f4155841b119615b46b28f01109507c627a86f103e22452378c4f509e61ad437b82ad1d4e3a6a27ac6c509e705f45b242cd920624042798846831b063414c818d052e0b34252c3fd108a23c447c85eb0aa218242f888bb11ca1be478b84271aca13d447a83290556112c79e84a4859b063429f80550bd60fbc1668693909a213c2a8860f108615ec74d8bfd06fe3b8a166c5eb07c21a4c29f82cd0e061bc437b855108360e7c4618bfd0c12359437f84b91a0d0b360be82cd055615ac2b4841b097227b447542cd82fa16fc71b88ed17fa12e41664765873e3aea349c903120213ce46c86fb0a4605f41188694831b01542f5818d07c60fc41f688450fce1d9c15686f911ae05f40738b67119a2c620c6c18d11f21f9c3b388450953154430485bd04fb0ab47b0814d0b7d06360c685eb07de0f8402a84f304fa1f1c427874f0c12210c2f8841b11963594425832903c612a213ec3e107de1dbc741841b084a1f943b28143047a0ab413e84b90d2608bc5a189cf03c2013425984b1049201ac28a846304ae274e06885090045273e5a181e311d11dbe1f0844506fe1dbc1cf8d65069a279a3b7c7e50eca08f41568caf0d27245446f89cf0e0109f613e8c05122913ce3f48903108e1bec3498768831b17ac0c683ed11750c362c28f04831b17ac0c6829f07ca23e4768854b0c12184c2de85cb0fbe20f47c0875e8507109c783427d9da2152c307857b10862da43f781f18e021a4c3b7418d9c1a17aa0b4cecf088902a62228ecf0c3101562f580a9031a01540c381f10a7e046c0928f15047e32d41488ccf02d2065c2e880b706b60bd40db41f18bd6063402a81cf030e04bc619827d19e20f9409280a903e215a213ec53b025907c667881cf186633842f5812d0a7613840f8825d0ad605ac798843283e3146428b8dd70a12390202ac18d0bd60fbc21f8d1f186607c42b58da90a2614fc0968db300aa09720f8c5eb031a02a41f78d1f087e01dc7c4844302d2158c2e882bb1a8601e41ab835b05b60ec417a82450a3612ac50e84e91a722a820c6c5eb1f1604c40c38d1f07c210fc03b89d3097205ec1558e37059a213c420852301df08b46d740a98bd63e2c05480ef030e0494098811b025e063429d8be305062f8c12f85eb1f1603bc0c3812507ca04c408d812f031a14ec0e78c33020a0e44054817b055605a42e880811c52070c13e8e0503e22f9c5dd8e3709e62fb20f8c58d055611f42f58565091e0e7c0a08a7b157a0c345da8bcb03e22afa5f1c5eb1f1603bc0c3812507ca04c408d812f031a33c45d28cf1039e30cc71484e10a7636a40b58433073e20520c6c1cf18660e44054817b031a14fc14182ab17ce2eec7c684f31c6d0a0e1478f291cb5073e03f8c36831b30cc096c1cd1c5103be2f58f8b01520f841f7843f1a3e3e24619812d00ee063429d8da9197205a461385d1057602bc11f8f0d1c52123c1cf814107663bac12f8e29050629ec5f48b0317be03bc5f140778ada05a403b418d8bd63e2c1f7843f025a347c619817b0972063402a8e29039a14fc7c7856a831b17ac7c583ef087e04b468f8c331f2215ac288853f0772336c0c681cf1c513e4625c85eb1f1605ec7c7c2ab1f1904b668f89d302d204b461982bb04e210c27c6ce37059a20f27c5c3f107da061a7c4c0810122060a4e9c9d30ad5396e55b8b03029e2d4a2e8c5d10311307e72d8c1f1f0f10942b54ea9856e3aa27b2c0071452))) (q (q (ReplayFast.packedGroup 6 0x2bd40188d6e854714942a5860f0af6178c3758cad156a08b437186e70dde13dc29d84b917fa1b8203dc07b0272152414f82a2821f14ec166407b80f6043a242c4531469043e09c85250a9618442be86090b7a225c439884d00a20f8444080e7021e04440a48b3b0fb10a8e11a822d177508ae0bd82ad1d3620020d6c5250a96184c2e586090b7a3e0436a41398a4a152c30985cb0c1216f409c81ad00f608a465180bd12e205ec3638a0b08361b2a0eecabf05e606fe12d8d80835b04e4292854b0c1216f403d80bd0d9901ee292807b0a9504e60d686df027214942a58609035a16f44ec41398546152414f889d159204e4210853d0c0a3ae430c807d1a1e06be02d8e28835b14942a582a3113a18242de81ad0d8634c411e81e30dde0aa409b87650dc106b6151889d0a4a152c30485bd07c204e45648d0710bd04e6292854b0c1e178c308857d0c0e16cc2d386090b7a04e46788b990faa21f4028823d01ce0aa40878149022104e6292844d037e06f464a8485098601145628051060a0c240ee81db0f9a08ac0d681af03de08f409c82a8958b1f1c7098d52913b15241ff86e30a4a152c30785a7108a014442c8abf05e606ac04b81db037a224a443c2f11c5d1c7e22681bd06121212072c0e51d062b1413442a38a4a377c2a586090c2616f42e58e5b0546282438f42a38fa62274636823d05460aa445082ab026e221c75d841b1d2714442b54e5b9bbe14942a586130b96121c65188909c6f18144b383711f121ef242fc85f10c9201e05e8806877b0ef46b8c321149513160808ec702ce11120dfc44d098a06fa55fcd7116722afc784471f817a1b3a243c71f112110b621684869a9714646a548d18a1e23426dec0191b7932fe2898cbe9baf0e241ad442d8a7a10b2564cac90bb5241602a8904980b115c60243738742375a09cc05f02710b861708372965714545954dbd801a36f21b1c23f06c5385e5ec8bdf063e2f9a704cc0f06a937a65fb8a5306422fca6d9c519049a36ca542ca1d068a02446b78a84997f146465f8eba9bbb02445164a0f8a76283a6e6c51b0c1a0ed47514b9b85622f424b8c2cf059205f421b480b85d637323c5c8730f1625c4633880a941f05fc507445d88ba2e6a521c1ab04b2290c237478f8f1e16f44074db58a3236ce6eb8d4a9b430e7c20d8f511d752b8630985cb0c1e15ec1178ae116d1354e11e826a9a97090445b85091c5d34b64078e1713b125d620d8da51d3525b670b896c901f25d440780bd10ed2cee11e8ef4951300841718c1894ff007c1a24a69844617dc0e349d99a5a21da4b3cd091aa618123a0c37109d505760ae8740900b29a453f8a8916751e26402878912ce02f443647938a421e4a3efc49913b2102428887de9a631ba464286c29a5b1f2c642887090bf1f24642885e89a7134c24c4b5196a230623c9c5230a4a1e4a683c38905e63d541ad872d08f530ce2878c3299e3241c3f58c67109132fe20d8f350ad5227644e81e30fa531b644e8c850fa5319e0f1868e964308fc5904c3788e2273a619c51508363d2c5fe4c0585de11ca3edc2b90fb52fee26e83428187030c0714be983860a325f1c4531bba0b6454a4bcb873a114c5e246498a7e19242b482230529135e15b84d711492c6e1788b1a976b0bcc2394abf88ae2afa590c1b3036a30545934b1b88a60be447d4b199f12111258bc41d088909be1378d168e4305f439049fb9c5627ea583cc971a1611ea563cc2908ae3942510c47b05de288255fc459116d035e74782f30a1a11cc22c80d6871b0e341c28094957b020404881889543114c7284a9b8a7e0ae47c349d79ac20e244eb8f709527008400781b687bf0e741ef4a8583760dd450e4a7b9b92118c25841a7834e12ca524c1351a620ee2516cd811d9606ea50ec39f0315283e60a851a93db01f45fd49cf8762146a484c4c709f924061cf851a91f73054710411d851a047414a48f58262046c14848ed843a07a22c7cb3f0b1a163a1d6c97b075d0eae1d583ad068a34a420648eb801e283a45bc0e1116d23a61aa8db506ad235e24583ce91ab3cb476d48d39eaa02ac19748d18a2a122c1ef417782ee0252465c0c1028922fe0c08628916f03640114843845232823efc515092d1df61238e928edf070c459476d855e0afa3b4cac714911d9e05f82908ec32c1c7294737848a146a353ce3d0d3b163477646918d1a28b470543a7874e37a22f6c54f00aa129648c87f111da1294468454f80aa0c0c2a786a70bda1a442a687e70c0e16d447246918d4e153430386910b6a210c2a686070b6a1a740be83ef0ded1a461f786908bdb015447d83ef0bd91a9e02a87730e6e1d2479f817d0d6a0fbc3b3454f8ec2153c2a686090b7a1f84637883f029a1a72348c7c712121b122f6c8510d221c12185c0e7047a0acc1858a84894b1dc442788f90b7605f425245b58566306c39985ed18d10c2e2da830b0b7a17b620985ed054916ee54985bb082617b609b81ba8bd7067c738454f80aa234a181c3030e920c0c6d087c686073be4156829b0ee507c67c18d3c80ab0c0c68e86a7060614cc02a85eb07e21da41cf8d110a9e3d4c79881010eda0b4c0f888490e92384c0de81b1163507c602a83030a661da46888f530eda1a9c2f687e703e225f44798ce311e91db629984cf1e821df20f8c0550606) (ReplayFast.packedGroup 6 0x3b3c74d48c392621fdc46187768de3132429e8dab0de12a3e26486f091870ab42bc48ab90a61dd42a886090b7a09f43fa45a18836230c6a78e9282b322ac0ac85a0951b078409b8ebc90772c244f743db8be6359441d83db1b29297e66989008e8708bc5b48ca11c1612fc3a14a518fba08f43ae4a4f882612e4533492f944624ba42fc92710be214a526c3b70dc5291e2f98435095d29065298bf3064a2fe251ccb05165e041c5b34a378f1210da51ac45b0b1a123c2584a29879e0fea3d3c7a7111e207c15687a48f4f1e9c15882b30f9d1e9e39e875082f3110c0bc8dea8f131e243d389ee9443294c6f98b669433294c5b3810d160928460758f4c941336e41b684fc913b17cc0d38021113927de09e80d093b32c1455c815116cd263e419825c8ddf330c02b898e8dc71b8c377415d82ba18043588de315e630824c7c38f0a0925fe6cb836d12e32c6418d488785f2221a30dc61b088925b60be86c68f9316d43e447398e720acc15887c88e731ce4157874a92d3078c41640eb94be03ac6ee858492cb040c09a490f90b2056449e4825940e20945af48d392e625bc2608978915f25cc0f1880c8fc311844bf87e0915720ac44d82ad0f61228e03f808109d92276230880e9103294c5fc832317ed21fe4bb84bd12f1098e131873b9c460abc158873a90fb143c4074871896a087c257433b86e61ffc782833b0b09219e0be889890bf0ac43ba482586422d82402ce2f12fe20120d3c317131e17cc04981a6901f38d425747ff803e1ffa404c4dd0ad9201e1a08a1c900b145c3f08e2e8fff0d0478247e1866e12d23eccb0b081515063ca826086230c4424d449f9d1e30a2107c54102fe127a104c20f04122eda3e6c3cb0a351e561db8794858f0b1c4e646e980761ba23c4cdf315d11e0e3c4878306420c945fa478997e229341918bee8ab71e244fb44cb8996156a32bc2d5139a0c845438a730f9a052c56943a78cae0e9c01147d7864a0c8c5df47cd95c60c8457241ef943228f40f78a308f830d542f982608f57007c18047a79a7e27da2f5c4c719d217ac59f478f898e3952163c2c703a620123c5c44304c11e26599832516611e0e527831f14a11d961ca82608e03080c59f42058e021bec38282050df91d6653c8500847700ec17f4237847608da10fc21f03cd1d1625884b300d6334a38fc03901851bbe01c83008dd336b418046e3803e003c07146c39a32311c702466f946e0c7c51c423b847619ba35ec5150a222d4235dcbe714960c945ec464f966a193c6478a468d730efc5f0432b94960cac5f346959b2a36e450246919d8e15aa337c66f122d193e508831f148108de11b89128aeb15d42a546039e1202b61798e7d121e00cc0378081015a0d2c62b45f1953614fc20d8bfd1e420ddc1a28e190a47007c09f44c38a7e2ff2151ca9b08463aa46f58dcb012908ae1cf808b05b6103a0d6cd9d02fe388203dc53f0ad500c6018807b035a193c3e087590a9a184c2e588430e8906b603d87ab006300c40d683e9045601ec3a687830e76148c114854b03c61a5430481550ae508ae15181ad845606b403d803101ae1e1a166c1b104d308a4103422b80f6000c3d341ad80f61de2087ca8d04b9035e59c80d680f7043c11581ad00620fbc03d422b835a043c292854b0c26172c30485bd1f02209203dc5250a96184c2e5807a835b043c01881ad07de21c20d6c895021f06b4087803107ca0fa429282cc835b00c408783e507d221aa087c1ad04d21494087854b0c1e15ec30485bd0f1634b454785f1100d06b611584c304d21494087854b0c26172c3038c1b0c1206b41c486910a4a152c30785e30c1216f44078ac918ce201c3ff871f0fc106b62de81ac8457043c134822b1bbe14942a5860f0af625a43018a8f12ca17c629d8ae08457130c1348525021e152c30985cb0c0e306c30485f10b7a1ae41c486910f1228a41758edb06521e3c5b984b90a06089c34a822b05911ae613485251b36247a301c96d12d1130e1348525021e0b362a586090b7a09f4401426980620fbc01880df04d21434166439b85e606cc0da804682af055c55b42cd859a043a167c2ad18e90b36292854b0c26172c30485bd1f021fe2134c03101be043c1348c67104109a6292854b0c12112c51482eb1b020ee440c839b0c0506b67c087f4821f14940d682690546152c30785e3059a21cc55a822d10ee36bc0878868859b21cc656886e84d3149416681ad059e152c30485bd04d22b244ec426990ce14942a5860f0bc609a2167cddf10da0b360d682a387de00c20eec41b1ba506b60d681dd10d509a641f871f10dd077601880df110a35f442c41ad90d6149401880df110a36041758a2911210536212813991a630fa072cc0518522882045c39f1c8606ea018c03101ca1d6404586bc81cb00c4292854b0c26172c07286e9161e0ab436940e58a4a152c30985cb141200c443880310fae08f4292854b0c0e16cc2a4829f02720f84708887f04d609a457d81b9037a0aac45788a30b7214ec0728235115608b458941398062225203dcb0f055a2022018c03100f61acc2a886090c2616b42e582291946000c35d86b902aa1adc10081ab157d01ee045803100061d543a6874b03ba1d42018c549053e14942a586130b9604e403d8235054606b411882cf029a05540a98b491552)) (q (ReplayFast.packedGroup 6 0x34047148351059b38740a6c2c51605022e6c4845507de33ca00ac067002a0534166808b085225f4018896100620f6c2f684e50e8e166c441442981160b340338015029a10a448e459b902e26ca214c6251b2613242148eb3085713f4207c0b90725022e0338015029a179c04541479a72103c206842b1d9904c62cd8e9c8117019c00a814d059a04c41fa814d1cfa09546a6808b026e218c3d789af028e20a2098c03109923ad40cf8d6d1e4e364c098813304aa316416348af988a278c0f342cd80ce00540a688af099600c444c896910520b344d944cb899608d419c8ae316be2582571c4cb067208d45718b5f873e3c14099801d12f62c660e58b76899708d448e8d81026204cc66d8c630396132a457c067002a053479180311342035c45749a1806224ea0a6c3ef029a3cbc01889a1134b0e2449249a182623a6a0a6c3ef029a20262d0827d806222ba0a6c235083604c474d8c41060e0734404401584fa00540a6881d903a00c42f684e514122684441c75b114e22c444149a1934a1d1c40bc9af19c626b23a3c8310e8e205c458c3091e6520762648eb309fa397c68780b919de2c623c8c58509922a3c2878eb1095e2d7c6628375176210cc010808f03cd053613e8067067a1e441c48a9102620534505479184fa005419e803110c61e444b58207934a06c411482070ff91e461f78066867b13246b08a0c802b0054033827d067a16121c3c03110c620740188229134a078c5a187ae867b132419e8ac31d6a35b416d83870bcf035c1fa401580ce09f425480310992115475a819f002a0e2412a8e810a062b0c62f8d0f0bce34cc0a182c6802b13246b68eb508aa2d7c6628ed5002909f613e8791132d1f8611688b08f2309f403384a987de255213ec4a9045f1e4c442803111861f842a586090b7a08d40d3822f103209f43d0422f8f26152c30985cb10320b3c1178791178d12a603383ef09511eb63d68b0e901304c409984ca8b0b00c44cb438796be2022056c06503e5019e03380ad053e09744d083fd08360e1c4bd839b0712282c4ba83ab9a522eda1cdcf2f17320fea1c3c41b130a10241c3839b07f50e1e79783ab07f616141c38e9a965f36fc6c04a3b867236224d0c29f04ba019c05683fb046a0e046c08d0b1c51019e033806500f2020c0c1829f0d311e8e3d189a1103a26940de81e3172524be669862e898b24ec4978936815b02b41fe433d899206cc22a8eb514760cf459741699cfa2a4a056c0ad053e09745498e7d07f502b61fd8169053e09741c08b79015a0a7c2f68c970632292c4748dbf1a0502b614f825d036606d461480ad182a313c50184c508862fbc0808d0f1c512fbe06881431a1e132a262c505098a343c7bb4b79853e09741c08235192e38a20b4c16907f528ee43e8463870a3ac47408c4482d30a7c12e81690a2a143c22a8463077225ec4c74169853e097451d8169036e25ec016803b006605141dc851118e617b45df865682d30a7c12e81b51852011c60a82f30a3628340b48b791d2128ee14f825d070200340cc8eb1046a313c71449bd9a1227d40b78d9e92d326f44b4889f105a31843d942a394d6130c15184d90be11f5e211853b083638647a78da88cdf28ec3eb866e97cf37ac1ab48af901a1e3443a8977115e31823edc53f0fb523a603b8f7089ab3094474407798860d2c505809309aa01da5f0c5d708f12b4e06f825d1b6a0fbc545418b81aa036c20d8a6b024a359c2228479069a35440c543bd97be2f641de8e168d37145c71782f708f10896112869a95971944274489784c201523d6c827112e0ab43d649e193c2146a554c18b068a2d140488d6f081528467ac847900ce359a2b1c4c90ac620424ddc41b1552102c28880a892d325a44dd4625873e28446c040b7816e1892230c51508c20bfc1dc4a87896a12bc26f8c44950b2a143db8a1c8153106c0544655906e12c408784dd130502a65df80a88c5f1d145fd84b48c5b18b432a862e94ff2a1c5658a728757106c7c483ab1c32102453f8d28941b28345478ad30a1e3ac25dfc43f1b492e666c0841b17312ede2888eba973303ac6b24731984e32042b446bf8dae1cc435f86ed1e261cba4b3c9671a121084048861c82d33b1c080816702d12de60a1816502e205a22b7c1e718a2023c04984df1eea15ba5b9c51b12963c12466c00f001a137c26e81e7068612d2348c8cd0d212d860a1816f02e215aa5afcc51043a0aec0108f72867b0cf426e84ae8ac733dc2b3417989be15842b181790889175e30685d690130d0c76a880896a32a6c6ae4b499d360d2a59dcf0b16f12ce626684b0966b0abc42b4b31824a111234dc69b1d16102a1a0c02306823a1243ec4c910fa2a3c281850f1cd23ac21c2c4c907120e145978eb10a1e20447748566965f3114628808f163310cc662487d951e35a443e4807900e22da589c33508ca373a585ccd31616146c0108c3a9617334c01187b7095e3cac25a49d593aa389a176c2ed0f6e2e0252fca7514bd2c264a88a23123d2bd6223887095c315444348ae112a522ae7b58a9b0836130c15b8d471e4112a601888ab0b4220043c284a910d12ba60188ae31e2e2532571c7930a9618242de8ae295cb3d845468c1095c7200c435827d0f0d230e461885895a7132475984fd1cd200846b44ac59186215a554cd6f1a56) (ReplayFast.packedGroup 6 0x3484163433588f6342c103422f810e13a20ccc0150a7e08fc2c68331045e066428a87608663005429f8730859b13243a741e5989e081a0ccc015047e08bc28a858d0a7e0b340f28199188a25ec628808f07a60a520f2c015045e07941cf83f91536130c20d84ad1e41079600a822f059a1634034853f0ade003400e802103ca0ebc1d883fd002a38f429f8a9b12fe313c02a82611bd62a3c10342cd80d2005429f8269033226142b742698a2a11e411dc3b107f508be29f8ed3161a137c45242178722225a103c23516ed080e11487e083f307e469b8b0e835f035406d8022822b2af461c410b8336348a03bc4df09ba025200ac0150a7a01dc213856b0c3205bc6c54077821600541f480770b09042e00a82d102160d4403bc07704060052085c077002a0f840d7800900f2020c04281150cc233846448031053e0aec33a865f0ca6042c32041af80ee176c00a807707c206bc101c53d0ac62604264821709fd01de00a8077040622641f08874840701dc00a820312c20f9414f818716ca05f43924203802a0f844de895480ef01dc00a803108b6136434e8e1480ef005403b8967035f00c4141899680ef01dc0d7801504063c5c4cb420380ee06bc49d4077835e005410182071e2e1e84442852500ed081e0d789390407005414181af046a00544a6888507ca0a7c78c41af802a1084684861d00fa181475c823507d20a7c0d741798a2e3bea00ac0151d4a080c00a817912c214ec01884d90d3a00c40f8c45b03e105e611a8203002a14ec21181790e62081c65f841b12ea1f5c6d4861902de381475d840d069e1af40f9421d8a2a261423c420782f20d42101c2031d4a0052101c203040e087400a853b046a08bc1cf8a750476037c6c082531e6218945698db5026629145bb8da7091e15a2129ca7508a6221c480423b846a0a7c0c389b50d7e08b44338b58845f080c10e89968407005429d821d07de368411a829f0405087601882078d4e00520bcccb9084a13645d282bb043a3bca054c0a90f2e14b43dc40a98a5e14c44c54015802a02a40bc8207006214642c283351d2a352c4b04207802a32fc0bc8031048207b428c851305a61e8a0bcc0150a263df411a851905a609241278a968153081c4d0820702f2005428c851305a63df4054822f123a08d42898f31152d08be12684cb053d02a610380151efa02a449d420782f2005465f822f006224b41038862845f08bc00a8cbf123508be1178179002a3df411a8241197e144c2b7851905a6145c11d8253152d08ee1dc865502d208ea117c015197e040c14f4179802a093c09841479afa180a098c51708e904b616d89f080a73c0c4438ac2802b005402940778a96184c2e587ac80cf2a5c0cf8eb90e89014e02983f4802b005402980df07f9014e03b8067002a04c420d80531e5e00c409683fb134a2cc2096c3ef076e25fc1de85ec80a700540988053101226ea029c2350262106c033801507de06ec6b7808f00a604b2098c01504b6051c00a813101be05e41c48d611ee22cc42648561184905e65068180828f005409880df04fa005409880db01aa037c033891b0cce2c2c11a88cb022e04940bc8745033e2a5a098c01504b6005409881471eaa35847b88e5f1a1a13241a3414780ce08d40a380310407223478c89a6828f00546728067028e161c0cf8eb9096104c60988a0d011504c600a806700ee08d40a3808b0bda33940988df90a8230b41de41478a2a143c1698a96826317b425a84af09be36e40f38cdb077901de03b8031002a04c40a3825b0316037c4aa4147802a04c406f8077030104c600a813104b62afc1fd4131802a01dc045841b07f60314070825b0f2a2842045c031126501de00a825b1a99019e12b801580ce005412e8077011604c448e8ae912c104c64bd8131028e20741cf8d811e0a0d342828a1f1a1e015c62f8964828f2cbc3c84131952625ec1c081ab026217b418c8147073e3c1419c8031113226b43a382691365051e117899682632cbc4d08235152625ec1c08e29005a080c0db8019125d02a63c988c2811701dc1fa808b002a09740d9807700ce035c73e80a913e20e1c1cf8a751b0235940a38c370262158427e84ff01722922054c4551d62063c0f3408b80ee005412e80670116035c4b0803114762532045c01504ba280c11a8381059a38a203bc01504ba019c045897b152602a4198838900ee25d41d58e9a80ef0e2419e807707de2352198c067002a097404580a9152625ec198841b1e5e27c46a88f048663019c00a825d011602a419e8031095102a65498381046a02a41f78e290b16289c649838b06b502a608183ef015206060188924815330cc20d897b150e0cfc05485111d7634a409f807d1b21040e1f7891a8117005412e8067036606d4045810307122a447b8842907b6106c4c28e9b0662060420543db87b601da214c389003e0b6c6eb858b199a186a081c10314d6106c4c28f2f081610246cc89f1003e34a409f813500fa324a081c3ef02060d420c0c181143e15621edc45508c5040e1f781b30992115443e8eb5003e164c4578cc500fe023c7408c930206110409a408b802a09741c08067046a022c1ed8c051c52162c70e8c9300f201fc03e808107162d245f343db81160fbc1a88a6b083626146198cf308110d4601889548117362411a83810116))))) (q (q (q (ReplayFast.packedGroup 6 0x9a6134801500f606740e18141073a0adc1ed419d833a050400a807b0a7e0cc47038dd5099e0a0c28a845319b200dc01d84a107fd0cc60a0807b033a0adc0d38014856f005429f823f090a0e7466c80e1073509a600a81a7028106760ce807b028209a470383fe85072f141ea89d084d300540a0819d034f14fc16882cc833b00540a0807b047e374422f845d033a038445b80791ce6322412b8a14833b00540a0807b047e374429f8d7305a2275419a842d04e60f7c2b2849880f705040ce81a700f6065c2fe8e2b1a123514213894c80f700540d3819d028214fc13484d7039237c463b8d7304e20f0c03d4269834e06746e4823504d237c40e4807f191607ca134c015033a050429f84631ae609c41e1856a834f06740a080150a7e08fc6e8839d03460eac1c0419d833a096c0d3422f926e06c426241a7833a095c6728586833b00540ce84d7034e31140a0842f04d214fc11f822f12f62a4c09f8283056e042c15cc3a512990ade0a086f11d7a2532141c0150a7e08fc30284c902160f1c12a8290845f050400a8f49034e05040ce801504d21a0c11741a7834e050400a82d1033a09a429f823f05060ffc302838909921352141c269028200540ce84d70de20cc448e860505061ef418384fb03e50a0e62f81e5888614120d3c141002a0b440ce8bd509ae10bc13481a707fe181421083890992282c6a18718834f09a41ff801502820b440ce8269085e07940d3892483cb3adc0048e8c834f34241558421071e11140bd85bf10ad06760d38269002a050411f81e515260a0c15b894d1b9e3c5c0ce8b12856f2a6c3028e3709be325c02a8a270cce37ac3e04283834e07944bd81ab04d200540a0823f0506373c21383350c2a0ae44a5813f08210a0e584892483cb069c00a81e5028108be11f8ac7050639420f2c53f047e09541468291056e0f3407b8e310ace2b1c22a822e834f069c11a8f5b16ed069e0a082d104d2253400a814105a235cc11f86051a12108471b8273118e069c6bc8515119a0792141c53f1ece03dc0a182b9052909a60a0839d0506005411f8dd10a7e09a421781431ece0e840ce83ad036e2a4c08585090de10eb65ea83e1002a2e5c56380791ce60e4c28243a1802a135c1ce823f1ba235cc19a842d04e635e42b2830f9dde13fa134c141073a005411f8dd104d2067418781b7073714246e1430f82820e7400a823f1ba211c41dc4269846a05041ce83b91a162dda0a0c14104b609a41fd42ed899e3dfc2ed4269802a09a40a0823f01b203841878abf04ae3b941fe8015047e14fc1768a910046070c1cd8c76861f050407080d9002a09a426b853f047e0c3c54283ad1baa16e426788eb05720e840e188b7188e01e42198233085310f428143ad8282005429f826909ae0e840e483b318ed0e8600a823f0a7e050406c82571ca50c3e07080d914be2a3a134c26907f50b36570895484d30ff400a823f0a7e05041d9851b046a038406c826908b629145938a0f0e6206dc05642698282036400a8a9b01fa0ecc29f823f04ae3c6a0ccc01700360eba0a3ca93075905061fe826902820b340a3819907f62a4c21180151d522a6c28a853f047e0ec464b8e0500aa2a541308cc1001237aa0ccc141028e25ec5498269059a066400a830f075e3bb42f8430f8282280c00a8a9b028e25ec09f853f059a09a4211823f0762325c702830e828f09a40cc8429028e0b340a0826908462b241fd83a107620e8c24f8315192e01e43b286788853136475a426987fa09a40a080150a7e08fc4bd84651ed617f4214446588ca0504134897b15260054166839b075d1196254801515360504134897b027e2a4c29f82cd047e280c2f883af076231cc23244a9859a09a40a08a9312f614540cc801509520e6c62583ae89530b3428a80150a7e08fc254890107f512a60a08a0304d20b3428a8199002a2a6c4bd813f152634141d784b707620a04232cc97061f01543c5865684d30b340a080150a7e145454d80c90366095428a823f0ec20c3c0e4414187fa06641668015028235cc1fd842315361454134853f07420e7c1d88a9500aa0c541388e870ad608d454184a904c105061fe82cd002a09a40a083fb07372a6c29f83b11d2e01547ad87c1087a37ac15b856a8283005429f82cd153609a46b9823f08ca16641cd8bff02820fec13483b100aa12b47608b8d0a0912b63c58261060e195a232c3fb002a0b3411a853f0a2a2a6c0648d73033208fc1d0839f074611943248271040e12a601481f288cb12c4466862e87b7005411f83ab07b5118e00a853f18ee38ac1ed426784ce3c1409f8091068911061fc84330466021c3ab442984aa394a166c2cd07f5109601d8cc087f301f456f43db802a35cc13888a4866b14fc14a8cb10ad50b361fe8335002a14fc11f83b91abe35cc166827118ee22941d5c48f1c550b3668582cd0846350424c84cf040d0b3600a853f047e183468583351536146c16684651eba336c75d88e9040d0b3600a853f1dc22ddc1668234870f08cc05582c68703392c2b44335802a08fc29f851b08b22c9c7bd83fd002a08fc29f851b08aa0cd42f88147828e0fea19ac015047e14fc28d833508e20cf61dc83fa866b11ec19a8d0b067a0d1e7398b76867b005429f823f0b3211ec28d845708aa23a463184d71536050c04a838f0a0a) (q (ReplayFast.packedGroup 6 0x34e44f88d651e0a104c00e8195055604c42a289fb052904c62a6860f0baa04c42a686130b960abc0b4417f826613cc6858abf18c608d45bb8dc903e5057642b815d161d04c642e8855107a04c436e416992da328a0aecb350fed05060ae8ded02810576099823f0282051e2a18453139d050609984f3157e050455f854900f60f8449e41418a9201ec4c6854b0c26172c4328067194504c6184832680cf21940be870e80a73c0c018404b809604cc03d80530a9a1ce430386130b96019c0988b0f10a504c603d8739057a0f9414f814680cf24b43fd891f0b6a1dea029c93d07c2249a025c04b124a014c025807b12760fbc30082bd053e2e0c0d8893e80a704c4033404b80f6014c493854d0c26098c025885280a7014c03d83ef0f3224f42a586070ef21fe42da892a8117303c3c7405387f600c4033805304a2090428b880f053e144c0878d0b181e1e3c0e5858680a700c4029807b0f32019c120808b100e2b12045c29f00f60af428b85130a3220dc08782eb181e2f4424d815c80a7019c018805307f5019e04580671249022e045806780ce002c00f80d9074609741dc829f07de0bfc49d81339a9a00c2033c067124a019c045c07b0265019e045807b01be03fc03382bd053e18047628b2480cf019c045814101c205fc50e839f0062201c3ff8a3503523abc73841418116037c03d8140828f06c45c14141853e0af43d38bd0811701ec045892502671e6413188530a9604ae02586128217098c48e89270eea248c42981950c7208c427c84131ab1036e263845b09fe063c4f989088117097414f83ef1276097414f806701160e7c19d8d8100f60fbc3cc854b0c0e380417f8779127a16d47b1408b926601ec3cc80310eee1fdc42b8ac5167e07843474067811601ec2a3806701b6042c03d82bd04c6095c5c181b1123d04564938923156a2482085c07b0a8e019c04580db0216278c141800f00720874554410b80f6151c04584551b9a2b0a06dc0e11202334c542408b80f6019c12e808b01b60af414f82fb04c601ec2a38c730bda04cc6f440db80ce097404581811e460972045c29f00f6151c1f78d8112020e7c3068f0504ce2dcc19f8455099610ac27f4067821601ec2a3808b00ce0fec06d835119a605a2033c10b046a09f408a80db0256019a08ac235053e051a045c10b01c201ec2a3808b19a60ecc28d410b822a08bc03d85470282042c1a84141828239f460982f9004618d456a4141822a08bc03d8547028201ec2a38e7d18260be401183b10349062e1148baa82d3146c1d78c1d0f6e203a08ac1151235050608589e303d90456706825c815b020c056410b88aa2f82056c079010a021c6ec8c8916ed01ee05682ed002a01ec14b810b07ca08fc07a853f1e360e941f4894c821702b4176801500f602b40858169022a25ec29f823f052e135c6e2829102823cc41fa414188363cbc2f88c011415045600a853f00f602b40858f15047e0a5c3ed8d6f022a037c1fa41159a22106c7978e19024a282a085c07b015a05a408a818b002a14fc11f829709ae37141488a9312f61f6c08f84410ace1324140810b075e050469d8e288317005429f823f0b322ffc14b84d71b8a0a44549897b07de047c1d78055144e066c0858261070a2a3a08ac015047e01ec14b853f1e2a0cc408a416982d2096c0c54199941638620c5c07b002a14fc11f8297015a135c0b48dc511ea1df43ed813f03161cb434c418b8a7e08fc14b81a682d3005403d8f1501be0fd403d80151e2a037c05684d702d20724198818b13c505a600a807b052e08fc78a853f022b045c14840ad80f6068c08a8015154e03d41f481c3052e08fc0b480ad038206dc06d803b026a2af4342805511ae09820b4c015047e068c03d811507d20f9415c8b26822b005429f807b034602b408a816905460fd20b4c0df1e62094c6c04115815a096c08a414790d23c644a94115815a05a40e081a3002a01ec29f823f022a123c244849109b2309410b814702d2068c00a823f00f602b40e08115091e14fc14b8489092213646128217033213840e287db033a03c465a81351932333c45f87191239085e0e082cd198200cc01d835907de085a166cc3708e5045614b853f114a159c6d18135087e04520b4c16904b602b20b4c01500f60a5c29f877d015a068c11f8169033a2a4c1d782cd00123362166c015047e068c03d82970a7e1df40b480ad033a2a4c1d782350f3e38a20cec453033a11ca0b4c015015a068c29f8169003200240db826988a62f8c2394169802a01ec14b823f015a05a40d1853f0efa2a5428a845f10660ee2056c1a3002a01ec78a832d01aa08d413482cd038616340568768859b005403d82971e2a08fc08b8a1684d3005403d853f1e2a037c16641a384d2005429f823f00f60f941b182e9154e068c78a85f7046a00346e48129079e01546dd82610bde07ca134c01504d20cd42fe81971ef10cd600a807b04d20cc478a80df07ea049445585a11d360dfc492892317a6214a198cf1501be14fc1988da30ad238ac60e8c7686630a5c11f8cb51e36307472542b78346359c04281c88507359c58a4269802a08fc29f807b052e08d40d3c291023e0a5c714419d88e2175a0a0c11f0762225a03dc07b05da050400a81a7002a08d40ce858d04d201ec0e18141047e117445b82b70159) (ReplayFast.packedGroup 6 0xcee0728b610486095456780d0850f2ca46298b95040d094655989db06422ac2123caff13d60c8457e418b848e316a07bc39f04a101a673980690cea1abc32f80f7055e062a07bcad90d5100de1438037036603dc7284287847e09740d981b501ee2e12140c379088909f611f8539050209f411f828682ff143c0bf43379596281218fca7f05aa0c7c122c5b1168e16c45378ad681ef145422b8545048a03dc01143359c1219ba199cd0f1cbe10ea198cd951bf20c641718408864f0ce4782430d88aa2dba174cf4516f611ca170c38d06b50b3617782f704890ae629c82f907620bc439b42b787121c62024c203046a01244e38bcc8557133427e42a98a86163a151c23f032a32d2140c23f05020a1e12e897b1ca617f46e2828f011e03f2141c4471c9d09f613e80d9076631dc72942819be209f613e8e4b0ece394a13ec28f051a331c2e74253878e0a1a128cf5d033d04c6098819f1ade04fc00584608483020419983831ed905060b68141033d083e7aa82fb04c1079e1cf8d110619067e1cf87d881c7038c6b9408b811633a20cac5fd052105a6047809109dd057622d85ea822b02d42ac410b86722b9a00ac3370045001e2a4801502ba001c085825302d1001e2a4801502ba001c08a819f0a4a152c30985cb032a26a20cfc15d0a9200543d241158a920054447410b82ba00c408a845b0a920054003810b16de312c6c184b903c21e642a586090c1e16f42bd819f03ce2b945b4883883cf16f43ee8a51055221dc09b8edc833f1f0c5b4875c82d3152400a854b0c1216f42ef810b0062045422d8c4b03c205741288e1e82bb05a428f8031022a116c2a48015000e067c0ae87a70f9e15e440d419f82d2153430985cb000e1d4439e8c750f4105a6018811508b6042c5b7816909720e7c39d82be832b1e9c63a41158a9200540ca800715e6152c30985cb0c12177c018810b033e079c08a89a9059e207a08ac115088e28920f3c4e70f7506560f38549002a001c579854b0c26172c0858195041e22120cac031022a14546b5841302b206520f3c2410a920054579854b0c26172c3038c1b00620af40f382b11c161a345cd863909720a8c5cf81d11712054c12c8b0483cf09040f38549002a001c579854b0c26172c307857b0e861e82120c1e70a9200540038235057a1e9c5de822d1115079e0858031000e152400a81150a2a35ac2238af30a9618242ef846905d610f41cc419f89ce22a2003c0070a920054018810b04fa2cfc0cf81e7110a152400a89990a9a184c2e5820f98fe1e6a0f3cb3f19d2116c2638c5d07123a0428181e718be08cc006801d04821114170820f1bdd09f6003828104fa152400a899884fb001c140827d0a920054579854b0c12177c14186130b96181c60d803102160ac43468e0b0972089c0268e45054626442a48015057a2fdc23f8b9e854729ec0e5428188ce15240038015021600c41c48d611eaa3dc42a782bd113a343c5ba87a71101001e2a480150062042c19c8ce915e60a0419c8ce91ee2152c30485df0506001c4d8854b0c26172c63f40078672001c17583991b0e17bc006800b101e1454782428389ce224a140c03102160ce46748f7104fb152400a8af30a9618242ef84e70f51099e3468a4f0ba5094e29287b084a30e7c19c8e4d1e0a0bac00e8af508d1069e28f84bd094d068e1cf816996de35ac25c8e2482bb153430485bd159a39e464d410b8a92119c00a810b127a243c42c812b82561532085c04b0062152403d810b0f02249c292854b126a18242ef81688217012c0ae80310a9201ec28f854d0c12177c085816910ae24c43bb82b10af105a60d5846f05d62a4c0d1839f1e620fbc6c08a4302460ef42a7415d809606ac018854900f605744938a23126a2514517870082bb012c0d5854d0c12184c2ef85cb08de096c17582511b020572033cd8f1b821772025c0e100ce216c2a4807b1282012c2a686130b96247c279870b02fa39243fd406784a6012c279854900f605a44328067175e328c283863e82d3094c02584f3047e153430985cb0c1216b42ef81a702d20d7c79f41a790ae06c4273846b034e2172129c54900f6249c128c54d0c26214c2e588430fe9069e22385431201012e0d382510a4a152c30985cb0a92005463f804a84a3152400a87810ef21dd42a683ef0c261ce475586b680971a242a4804a834f1d2c0d388650a9a181c42987c910ad08be0f08de68457202c6c0421d86e6274a10bc09309b507b629189dc815b002405641a78a9201ea0d2ca75073e388207bc0f71e35068e20c833f1ac906762a286c114f906060498c7882ff14547af4131873e04c44804175826a03d41fa4147878611120a0c175037504ce2a283d71aed04c669a87d8825b37bc505411586722dbc78f88a306e23db2070ce010a9201ec09980e1026211d2070c47b01c2353408a8141025a152403d8146825b314c096891b074a3c1208acd0b01c204cc11f8549040e36f40e4808500fe024c1fd85450c1a0c5c08a82f701ca01bc32183ff082e10f419741158a9201ec08a414793ae0ffa0a0c54901c20fea098c45908ae0a5c78a832d01aa06bc15b8b3a81c304c46f681330262304c07080d909e6313c23c8d67056e0d1a098c133047e051c0bf81410a9a184c2e58d4d02660bc417584f3157e08fc0ae839f0456))) (q (ReplayFast.packedGroup 6 0x2b6a075c0e9053e095c03a82490a6a03dc1d880eb1c0a07ac72f8b7681d703dc1d885350a360fb4075823502022ddc24481ca820304040a082bd046a061c5bb8815011e024c21c8f211e8e1e2421b89d88203116c0988391072e14245458101028605e2098c1870e2a1e2407f810100163b0c03e809100de1c62075c5350a36117c22d813107da04ec52b81c7093213440758141028a14143e2840905f23c120a2cd25057a056444040eb838e2ddc6928c9d0e3203aa098c3ed11ca015415e8303026208d41ac413186060af40c38a57038e12645bb8b670972134468787270e4610e43f388450df22a046fd40f787da061c29a8d81077223945e783a3028a03dc60789e506aa1e2438440f79832098400685ef0cad03a612b829f00ea14d40fc80e90052016c0088c4f1a162e342b8807f00fa0204057849b001a002c0e3813f033e12647ad850503d2252c67a831f00a903a6124829f00ea095c0fc80f707ee14d40988dbd05f60e043068ced01fe00d40748c190a36116c0b3820d046a0814211820f087a36a46d38b76841f25d438c4205857a08143e28e330f1210dc3234205840a1112106ca0b0712081676482448263095c14f807503f203dc1fb8535040a04c4106820f02021a445e7808f01222054331420f87ee14d4102820d04c210f40fc8131046a0cfc30c8da900fa05bc5bb8da7001a01bc32b420d9c0a2794140413187ee0814176813104c20cfc72e865707120c1a098ce051a32279472f8130840b3e242218e0504c107e629a847b17c636f40e382230126350433d40f78492095c02a8303057a0fdc14f80750a6a03dc3068dbd05f60e04676803501d2306428d845b02ce07e422287c51c66191a0fcc303057a3b24323416787023e24221843f1a52124c79640f784ae015418182bd01ee397407f8101001601f40b3806f0c8d03de12b829f00ea14d407b86f300aa0c0c15e83f703f2015418182bd144201547c48d1f1c0a231445a8bc102160d6c2758ccd1aae126207bc6f304ae015418182bd07ee03dc0fcc443144103de12b805506060af41fb807509fa141450f8e731a36343c1198c9d05c211146f786470806123c07b817d1079073611481f88397165c6ed8a04833f146c5448a9482631d6410740f7841a1d7a03ac0750106021415d801701fe00246278019039601e40c182570f1218b2056ce73015901d612a820501ee01d4672802900b60044685807d016602bc6c08143063d01d6102829f039a01d41c285530262095c12683b105a6067c6d9834d05aa0a1c1c68f051aca0be64fb8e74850f0b4c08081e79a1e2dda0cfcec317ba03fc09f819f0c96079c1438618833f067c1c6424d84ae04c414f8553070a061c10280f7039a36041268db309ca0b5417c424d86da2f7414381010c320af451b8de882630a7c2a98385030e081407b81cd00ea09345048261076204c46d9850509fa287c28d8d0f0466327458084ab1eba0912098ca0904c2061c7618c6301d6192c0f38b61048903ae1308ec307363c140758f1d02610e6e07f838d830e1e2438a424d849a29346398260870f14cc30c4385840a0fb414f428787f238b2102c1cd050e0fdc07b829f039a01d42a982491412139410283891eaa3dc41308d1b1b7a111400082e713c1081617d8205087a0e142b384fb16ed0e1615e885f1bd108161308d9512e103de102807500aa0a7c0e680f705f60fdc7aa89d70712346c000844481ef01d402a8257040a342c14f83b107da154c1698b771a1e397c21c88e5145a3b7c07b4205839a0a7c12b820507ee0a1c2728b77116a35846898dd6850f2e342b88504840b0fb46c088e4839b09540e68d0b040a0a1a1c0c00b0f55081614f83ed046a081415e815906b32e2452981d717790a1e6de81cb040d073612a807504ae07342b8802900b60044627807f00fa02bc00582bb027e0c7c02a8380839b01d4143825707ee0a7c2a981cd040a081c75f84a318e60cfe15e82611bd2110c51b4205867e081a0e6c055040e3afc0e68d1f0f120812143c29f07da061c2a9807504ae360414383590ae200a402d8011189e01f4005813f063e0af40c383818606191a1acc29f07da01d42a982571b020a1c12482f991ca0af463981591bd10a1e02a8695050e098402d807f00fa0aec6414287872e2a9430c4075853e0d6414380750aa6095c17c825507ee13946858d4d08ea0d1c4eb851500e21f142218c531c660b1a17cc3ed110e0bc417c82f3076230dc28d8d4d1ace0d1c4f88bdd020239d4068cd2701a10de638286b516c61b6a1b1cc4d0d090d66143829f0aa608d41b18255046a342c1ac43639a16221c1d88c3705a62dda1accdbd16310d4603f8cf8868f13f4730850480eb0a7c03a833f9e863ae42cb4075850e0a7c5838075067e10f4502823908610cfe29983f7110e0bcc61b839105ab39ec11c8b7680eb01d4143c25508f501d614f85330d221a5414383f70762221c17c82f3076e01d428d8c3708aa359c0688aef16c204f46938207030e13f466a82d50f121be219dc17d10890b560c382d510760cfc359833b0dcd0cfe35b820d0e420cee10681bd0cd10b560c38788850f0a7c299869107da095c5df897506762ca46298c1f172a0a1c2828a1f070d09164e6824506460b52143c29f0a661a441f6825712ea0cec14f8533050d) (q (ReplayFast.packedGroup 6 0x257c48e894d041e12e407489630f0e21ac158820d04ce257427f8227059217142de8c851005085e10784b901d2258c48e894d097e12f44ad8f6912b9083e43580e912c6074c3c3868d041b188c2e580e912c6074c63f8786841714ac159855d0c3e16f464d8a8d18dd03a60e9894d00f614cc10689590416256c16884531c0203a42aa420d929a247403d81b1041a257c11681d30f0e21ac4018ba119662d0c235869312b9083634185db12b6082e0e9878710d6200c1148b4a840314e404b845305ee0b3428d8b150bee27a20e9c86b100634744b0807b12c61764421413b95da27bc0e98af080db20c4105894300da06ac0d889b9157e25ba036c8a7055e083442182290b8a170c2d685bd183639fc4e0813b135e16b44a185df040225bc0368dd705d60bcc23689b8841b229c11488430b8a16b473f89c10b86306c15785570d4a270c11a8c0d03c20804036820d08aa3ad467584b919ae2aec34686171c1e39443dc420d914e210c2e285ad138630340f082291cfe27042e4857b0bbe26e45c5828308d5082e03d89c4840b0abc0e641f997d61ae4596417786de05da0f4c0610415052e0a58ab68337006c18883a68183030448a884d00f6245c2a686130b96210c3f7417b88a614d454a85770126088c18a867a81bb13640bd40c191ee0fb44674067853207a2024c04909720374033890b03360afa033c0dd009212e4033884712060afc15787e880cf037402a80c7054e11240d88c23109e24440608066837730d4196805a81bb015406382a701b901260638055054e012406ec9051226366c48c404980aa03745f6829707fa06ec0248d61118106ee06e8bed052e031c02a82a70a960afc013860f0bc6066c0dd82af108e366c42541bb8fda031c209844d09020fec1df8b3702da06ec3f2419b90920abc3f540dd818e0154153810701ba23f46cd890681bb031c02a82a7020e152c30485df0982139c47f40678982019a063c841018e236c11480dd0ec62d2c3f140dd81ba210406388db161e171c68e860b0335037642081f901ba238a0fcc07b03eb07a40f8c299039507a66f2807a833731c44704179856637d2063c19b11b206c406388e1024f14d408acd1d024d031e0cd88d9022a15240638179098e237a0cdc19b0a86210411481c711c201ec07088e30356329c0dc8268838f150c63d419b838e066c47041cb853a01d20e3c1c711be045425c8ed101dd071e3b18115099e238c29584c711ba12e43f18c85056618820bcc8dd08ce112c02a863111c504564208115045205e40cdc535024d05ee2c1805482f321043b188e100f6238c09ec5d91c15045668e88e100f6045447185431082114c0708497035606e452e41279bc201d42aa411591c2236402a88e30a9a18242ef860f0b4e3b9c0d884e711ba236c2a181f1108206e471f40c780aa238c470854f0a9a183c2bd80c7097212fc25e88db11ba116c2a18495181e34f2063c4f704622102060c0c11231031648c884f01830abc3f8406380d60304345806306920d0c04080910555018e06085050d160334093806b022a018c2038179018a025c229803b1c4231f4735834506ee1f7a062c0c50d16395c72f8344818b05e408a80cd024e018c060806b09fa287c1bb894b09de11cc21a8057143e36dc51781b30682031409e80c7012a095405a81350cfe0cac37c4179818211d44a584fc822b05e423a806b022a261420541798d16145422a8b4508150456202840108ee0334060812700d613f450f894b08e60b6c01d8e4104b630a41198e9107ba27b2066c0c100d6141427e8a1f06ee252c2398475130604540668e9d04b60954091cb0316a605245b24115880a045422240cd98be1112060c06b06d6067c22a8d011a9a05ec4c182db01820e3c778818f0376324409e8c288183067c6808d4d00760b6c1b5898302f611540358ef106a217d41c9839f037602cc0668123032e2d0406080c70aee0ae473b8279026a0ff2091c19f1a9a05ec1b58d01130611547788123037606cc5a080c702f1048e0cf8d0105b60dac22a8d4d13063bc41cf817b03760334091808d072602e405981270336151c2a98e288337067c22a8d011a9a0dac4c18ef1073e05ec0dd80cd0a6e0e4c05c80b307ca0a7c71440cd8a36066c0668b40833f27743e28a7082f734046a6803b00d60b6c22a817b024e067c73a8401079639020cfc18f1a9105ee1b58d01130610745ee417984aa0a2a093c127102214cc03d41278d160d145a283770ad9041e48589190982244207dc2231db2123c136849a8163041401480b101f6049c2ff8179020e05ec54f8a7704ee0744551417b82a205e60828029024e33442ff8a7303ea2baa093c105016200a45c68ce51556054457b40fb8162356c07d80b1820a0c7401485ff01622aba07dc105192e04140148ab9171203ec0fa8bbc81f704140bd812714720a6402d8c4f00fa002c07d416780f6379414e816700f6379414e807507c60b444a6416787ce01d20a2c2991ae505060f18e7f0b8232f209dc50b045e29b2098cceb042e3112080c1e1163903de116822910e503ae11682290dd501d612a807481d3092c29a8993033e1af42bb80931c0901d612b807501d203dc70080ea81ef0a7c1f680750a6a016c0088c4f1a162e342b8807f00fa02040068d81038e10cc30c84990a0a) (ReplayFast.packedGroup 6 0x15cc2e2409583621bea03bcb11158205445b8402981d200a441487e700ee208c290854b0c1e169c04a80e10fa206ac11481df00a21b3406b87f880ef01dc0148829012a196459080e080ef01dc014c029012a0f8c7478d1d01fe04e2014c7d10ff21f9c1f886cd00a2209c118809505e608d451e8029043502560a3882101a60254414807b105602d4411854301d213cc7988818816b153405a8608812b025441040d39042034c04ac16f0129034e3f386cd00a21f4441088290aa218442be817105d61054069817d022505c641485510c12177c56e416f8fa21f9c14c80e907e21b340c3817d00a2281c64b8ce50289059614c8539047e36ec6d8825c827304e40a3c095104104e6411873f07c61f9c17488130612139479940958fce001c41481b1012a049c08ac3e301d1041e0288a3c82070f8c0e540ff82f6380204ac73f1046025405ac5df09cd02560de85a30bd218240ed8f3918e20144409882907d61b3203bc07b0e7e20a4415854d0c26172c63f87d0805b01ec03b81dd09c6106c65c8da9084614ec53583ed07e60f9c05a8095005a3ab40578cbf1c0a03fc2f8820100aa040c37182990c9d040e03b853b03ba108c20d8cb907da29ac27180b5012a36a40168ead197e03fc2f8820100aa0f9c70280af053205146d8864e81ff01dc20d81dd14d600b429d8da91d5a25d2016ca6b00ee108c0ee84e3016a106c65c8e9b1bd600b470c40b587e60f9c54d80751bc901de535841b00ee3a6c08180ff00f614cc3138651020e13ec1c7875702de02d2083c41b00ee3a6c03d862702060cdc08385331a3a1862083c16f155a3b3a081c41b06d60dc46b140cd80120e5205ac41b1e5e066203bc07b019a110c261841b153629ac1f683e70d2a02d477080770b4202bc7908ef119e6225a05ac0cd115629ac2618b510be202d47aa40ff883603fa066c41b019a103420481650a221862066c41b019a03fe502807a819b106c1bb80cd01fe01f41c3807a81ff29ac20d85590c523a4c75d40cd8836194403d40a996da2dac1908a12805f08fc480402d83da349a004c02d001202a407f84090836002405480ff005a00bc00f8f04805f002401680a901fe102421e8009015203fc0168409083234bc18a8103083a104c74a802f019a287c2828a1b044e27e47008097007605c417e83ef053e0cac0bb402d8d1600b2081c0a9001203fc0818e01049e2c9a081c0a9001203fc0668103033e10f4204410380120a1c06684450832286a07fc39f1ae900be0548106805b02a414380cd168a27742224009833604e401680a9022a040c1f3802f00120a1c0b8814707da03fc3c481f50dee0c2438b40ff98a60f9c07f8d8d0a7209ba0fac7890e0d066e08a810307ce04e40168171141207c45ef417187ce02a4568853507da2f8c68b826d0555051e09c825b08e904e61218102822b040c1f3811508e5040e0548103020f0384501828704aa096c0a64103815224ca017c0a9020500b67338474801302a4004802d08ea11ec28b850f005e0fbc68b402d80ae00b4282838f1869002600482870dde11ec61784448013041c00481390bb60ccc21e85048273051c0838009019a07d4199813902d213fa0a3c07b020e37bc054833300e6002414380cd09fe04e40b881691c02095412d8698827337bc65d8c3e820f108420f80cd020e10f450d4107812e380405483e10076114c17e8d7516522f140cd4009819a02a408383e7084239cc00481470851002600d8009012e1a1c17e8bcb0061041e0418079154a13f467e850481530a1c1c480a91d363a845058a91019a04e2054c28714160e2405483e703e208ba054c2bb050e282c7008d970712033416682d100de162c1698c8b001e0bdc1ba8f0906960b5458b83fb01c20cb416080a90c021e0c08382250ee10b3615d82870712282c0668e0106ae0dd450d42bb850e282c1c48a91019a0aec1ab8dd7065e0b6c1738bdb06ea11c401d8b17187e286c71c8e210062180412d864685770e24396850483c7078c10242878886141450f8c5e84870f9c08ac50f0229028e0838919109e028c3f842338a4e2aea0bbc0c7059a24620a3c085010e13ba066c0cd1eaa051c066845507123a0462f414782ee115406681470e5a02ac23c82f700dd051e0bb80cd071211547408233019a0e241ab83391416375c78181471bde13241434147819a0bbc22a83891e06051a112c9190506213a0bbcf550199051e1218146819b35346c4822509fe3c0c282838f099a11540c78473019a3bc44ef817706c908966a682e1019a33ec0da868b08aa11cc7368f031de2397c4f982bb06863a6c11284fc85c3115425a8db71a990b5620b8444828f11140a387cc82972d4c0a58b6485a70d5c7b682d1815628ca121c24318521a6a04dcf710672275a04cc09901362d6a124cc3104910b3642785290fe101a603d8f031e1601a215dc515182a06cc23a42b98a4215d424142ab812e380479b803b19b90a9e14c8bba850f39ec03d428384520ac455d4281979a29940eb8b9084d32c0c0a88ab684cf18045ae421980fe086477f4189887e0622126c34f060d0926282805708e908be27e80011bca0df45688a1a842f039417e420f82523392105c3390566082c25c8a670966104c0f08c69193e326a106c5cd09cd074e29782b1097e2aea074c1d3042e)))) (q (q (ReplayFast.packedGroup 6 0x31240f4804f01d900ce033801103020c541e483c507760c5c23e804704e609c4090823f04be0f3c24688ed0066398c5e18a5903aa2e8a019c3250ab628ac531804102c20d84532820914620b5c0c8859d02b607a450080a5195628f2008c12f062a02440238299052e09941fd80110192173c2504011808e0a5c14c812f07f60c541ae80910102021c6078011063229e40908265047e097c14a81eb0386290460a83b31cbe14042ad803d0066060c02e815f00be1e2403b80eb0422162457c403d982a00f41aa8072825f099411f83d1078a0a54094831701262e3a090cc2b1a2a0484094c23f07a20f3c2458ef68243019c731804704aa011c13880b316ed02d61d38453036d011e02380b51a2a30ac11f88d6816b3454615823f07a2285a059c0b300c1011e13280670d7601840408317062a38e411f8d77008e0a32057c0670579027638a817d11090266477809d133a02644d585510c26172c304808b111d027604c89ab0aa2183c2d380e10356223c11481df00a21c7449a80d712ad026604c809d00a202bc38e409d813a26744d181b109ce17942d481df0452223a04ec0b5013903660de825f0c6a05ba05ac0af0e3a01444d18b07016a097c41740b59a3a1e92057c3f313310276033888f046a266411480bc8133019c56881991331011e1ec81ea805700ac057858b008e33940a64047805602bc0238b64805730d40158b0300b6162c09782c4808f162c0948268805f048458f40158e261c34376802f00ce1cd415780150e5206c404a81e3039a01b438d872f03c2116c62540158e1a1bb401780670e6a190455f82f3035606d40d9804703c62e0406c80150e5d018664981ba80bf027404c8a9c80bb02d4340805d00ce069402f81d080bb16b40d280b500ba018407081ab03ed07462d681a500ba01840fb41a5816a017403081a50ce2019c33b822d0a9a18242d681fb035606c4070866c834b069433680090cd5069605a80670cee153430485ad03fd02d605a866b034a02d41f68664816b01740308229016a07b40fe40b5845207440d2806102fa07d405a8b43005102d60d281d102fa07d4114805d00c208040338645056202d2100c3f3034907d632683f30c5507b62d785c91945074668e81a480bf017c030822903621a8c32d8d7f0b0232820d2c67303a21aac02e80611aaa06942d541d183a21a7a0d2c733034907463398697005a1ab400486a100c219740d88204834b1974339805f00c235fc03386ac832b15141ce8b970a1233620aac23f02aa094c0ca41a38362119c0d2806701d2012c0e886090c26177c2e58e0308d6111c04588851136068c44a41d197ca152a0d2c00701d2288c54981a50a961474798827e834b03a430486130bbe172c2358447011622140d288928117022c65141a5945e0692050c2bd04cd027604e80a1147901ae6018c07064a298a00ac06b0029069e6e483ab0965059e433872482ab38c46bb403f856600fa0a0c13f063d037666f869880f708b4060406782ce019c03d40db96aa2d5c0e88b5a817b06645dd408b8b5a0d7a017c029005e0fb4364402f81161b5403d86d901b602f425f86d108b603742a186c9005e1b2a06ec6d701ba001c36740db81ba1b3c06d86090bbe022c36a807b0db21b5c369844b034e380a06ec0db0c1e15ec04586d501ba1b4c03d86d9097a2e2a06ec6c701b6183c2bd808b0daa1b2c18684b9171502f606d860f0af6022c5c586d48117022c004802881171b3c06d86090bbe022c77386d281171b3c06e80bd0282150c04541418d9e036c30485df09ce1b4206ec0070dad036e03d86d90a9a1b5a05ec6c907c200a204ac20d161d015602a812b012a086c06040558db6025406080550dfe036c37e84491bee055443c4095812a1c0c03d86db0e0a08c42a686130b9607d204ac6db046213c402a86ff046a1b1404a86b5059e2d2c15685c50dfa16f415280dd026e1b1436d86b5055a0de415e8413177207c46c586f6812b13c411a86db04620a9a02ac1ed0d6a015404a80c1171617e42de86db017a1b1202ac095018212f40a080550e0907b604a80c1045a07b411a82a68283025406081ed097212f425d82010e09025604a84b903da050402a870509821bf429a84ff09fa27cc72f821514ae3dbc70283e70229050604a84b903da18cc73d84fd09fe1c1426086fd13e6343c72f853508a6086204ac21b012a04ac36d822902821b1210dc0090df108062c186fc83db1c0c03d86db0e0a153430985cb03da07d665086c483db08a436d41dd88f611cc28782550aa900de5508036831314ac141416b82d606220edcf111671072e22f876e833f0dec78a40cf9eae033a0cdce4918ca157a0ccc29907ce072a081c299020505ee1f3812682ef39c46b640ff84960f3a04bc177012e03fc17882aa82571fa44828847055e05ec095890282f7211c48288430b8a171c2de85b70dea05ec482823d1822315405e81e111fa2cfc47f417b908e23c43f48905055e03040cd88fd02f623fc25e876d0331066e48282af0c6e03020bdc45b02f6066648183ed119105ee48282bf097222f45b788e682ef3804602817a82e314bc25f82b11bf905be0288b071455051e2a586090c1e16b42bd8c0d191a2da209cc05106120cc452d41138f1209cc50c410988860d8a069cb23147a042457c40b5961e) (q (ReplayFast.packedGroup 6 0x34e408d8122802f006400b80110036114c2c8823f164e0a641e980f90475006e2298543047e2c9c30680cb003609746148d3900ca01e404181830295006e1da871e8033005c2a1800f047e072c00d860d0031006e00b800f0036008400f8071193a141200fc017038e00446858277001e006c04688b30a2a0b7c78785431abe12642688d39003e008c1fe803307123d5468d82448067342c76181e701f9008e2a18d5f07c2061c01b401f86020bec1fd83ff006a27d415b401b802e003c008823f1a16072c2a1860d003209dc459851504ee08d46af8b7680333c3c053825c802f007c00b801b003e342c00880190046081c12a8032807300540be888c8067006400d8d0b001e0cac03881090299008e11f8277084a097200cc01f002208fc00c82890c1a3c3a00ccd0b0022019c00c817304e632a47144019802202fc11f8257052603e400c401f8036342c008801f04ee08d4011847116ed008e6c2801f8022342c00d8235003e0a24714401f847e008c12e81b308e200ec00d82351a160044306851b0196007c7144023803608d468e8bbb0406038400c84710a8a055200dc01b002234745268009196d006e6858011001e347400d8009030e008c019832b1a7201c434c403384f606cc238823f0b2220cc04183d28047061c11f825d01c209dc0b3898880373474008823f00ce006c13d803307020bec1ff809b004638c42eb40338022006c13b827b1a16347411f803307c20e746af8119006f004c4c4403382da342c03383b107fa146c12a80231d86318c60082c680473dc46b084ab13ad006e68e8d0b001e35cc19586e91b7e0e240ca83fc802f0a640b283e304f9004e0b381a3090d004600d80170022342c007823f00ce004c2a1860d006600f477b858d004607cc67f80710f12141407581ef178e0c8c5e440238022342c00d823f002e0a640098067007a3bdc2c68037004608d201bc0651ce607ca019c039076e272a011c0231a3607940c34023847e38042a18d0b00ce00cc01183b107f60ffc17d83c3141500ce01982948047123c27f84fd1cbe343c54c4021838a134a009c011003602b400b8d0b00ce00f401180130762005c76b8021003a003400d823f00260ec400b82990022342c03382950a1e151423a81a907fa0bfc01b8b771cde084c11a8327025900de68d8b768047006c00980170022342c0118d1b1a3e07245bb4023847e0edc1d882991a16019c3c4801501c2012c17a8373043a008c01b829516ee1514687823507fa026c0a14037847e09e40e4818b011e3c940d340138036005c14c8011047e36f41fd8545006e0a546e481c900fe085400981f2806f09c40338d0b0065007e31e81c88037095400bc011047e019c00b8543142e0a3c0e18f0b003e363400d401f8c1a097401c88b70186008c22983808037070c2a1823f187a006c1c0803707f5006e58d897a802f0044685800f047e006c1478cc91aee0a2c29c8dc9003e00ec6e2832b010a01fc04780930446330400b8eb50f8a0ff400c843d01a1007e00c825c803705fc008823f0036097423a8a4c803717f40088d0b00ce398c7144019876e0fea00bc0e5019a0e4a008c067002238e40308297001e398c195801704b604d470d8443039d005e14b8a4b170e075c5dd4011852e00ac0088543052e0a2c288800f065601c400b813501be00e406a825b1b7a3964719814a802f04942218f15039e3712008ccb5052e08fc148822100ce3c2c71c8e1b00c204d406f80391b7603543068216801f08fc033800f05b2099400d80110032005c14b8cb505223c2c11081af1d11005e00c8011001e006c16c8265047e019c00b801f1e1620cc0118039131e00f613880339cc62dda00fc00f05b2019c11f82650022006400f803302520c5a00fc01705b2099411f8d4119ce30ac361803b007205147c4844507f9005e16c8265047e019c00b800b003e35045bd8181052a0a3c245829911f60fea00fc2d904ca08fc033801f0067024c0c083130781007e1d482d90036002c00b8265047e019c18b81eb052a38e467780b516ed0066008800f05b2099411f8019003e38ec01983d91789007e16c8265047e007a00cc011001e0b64132823f0032007e07a80f10d8600ec1964019801e0b641e88d4116f6303c61580330102114c7b68ec28023003c16c800d00320074008845f1ace17cc18b8d1519b602047b64011803a0b64132823f0022007c01983d90a3500ce6a0809101f9007e16c8265047e019c14b80f51a822dec0c08be880370b64132823f00ce342c03081a11c720472008c01d0032003416c8265047e004408289cf060230a407182991451004600c800d05b2099411f801b062e070c1488295002209d200dc01d0032003416c8265047e019c0c08295196a0a3c61e81c305320c6400a8dd101c20c02008c01d0032003416c8265047e0c5c18a81c3031a2a9c14883010532005459580e0801f0044010801f047e006c171800f035a0b945c2831b012200cc040836d1b2a346429c83fb07fa1744222403380220b94007823f003600845c2801f05c606b418d808100c20db414b86ba8023019c00880331c720182019c047002209cc1388121047e019c12f8181062e0c5423e83bb078a0f240198bc5091a2ea44768b3314c200f40b0806a807b010c0358c0917660da416b859f0b3a) (ReplayFast.packedGroup 6 0x142c228802501760012007c01d0032005c22a818f061e12e468082490006139400480030ea6000c0338af31a0235340d58455148e007c6388b3d037a009c15f860704b20ae46538ba714562bc40b182b50b66142c2278451008a0d9c012809f04d602ec007401f959a1f5200ec019002e11540c7830f0972007400482bf055e00a200ec0670032005c6a681ab000600244d887b117ae32946384019802e11540c7830f0972000c272800100ce00240368019136e000c00080670452180411940199a9a0004001875b037a09545ce401780ce000c01880010012005c00e80190021007600080030062002406b893a80331e34469818912f1005e0018067030e0a7c00b4001801200640338003003e00041a3801d022a39d200ec08f02d20c3a00cc00300320fc400dc00901d100660ee80191a1e00240c2801f003a139411c80b9185e01c41098eb50f8a006c23a85150a1e15540f88409019e095c163401b803a006472f80090036103a00ec01d003f025c700845315a203fc79b401d8032343c27e8067058639846a68e470012018c00dc2f304aa2dfa00cc0190a0a3b0427f800314d2006c03a8e28803713fc0018a690a0a3b0400483e308622dfa00cc4ff032629a46f0829d0a1e11cc1248e28802f059c05040118006019c00b886f0e9a00444398877007e1f2a00bc01710ea0064003886c8033019c43b801710ea00443a6852510e6152c307857b0062116c070822d03562e2c65384b9037205da00bc0e9002208d400880f701790046033801710ea21dc008886f0f9615fc001874c802f005c008886f00061d3427281bd173a0a7436f80d9107d005e436801110de019c43b84e70bba16cc001874d02f21f2a008c0e9001221b400888750027000c003401182f603a2002c05d0009003e02e8c868007003c001801904aa004a001cd1d0026003c00b80030036007400f8011034604aa00fc00f002e004c001801b003a347447c401d9eaa346c11f80671ac23dc45058255067212ac73181330665006e0078013117600246df88b5037e22e2001c00f0006002445d800f002e000c00480131a3a004600882590a1a0ffa001cd1d002606ac00780670256006c0018631003a13d2001c003122500762a686090c26172c045401b80ce00ca009cd1d001e005c02a8067003e004c11a807b00362ddc03080891eb638e406d804b018a02c200dc257001e005c02a806704ee09c400d80c51779006e0258f5b01a5004e00f8257001e005c02a806700263804154812b0036012c7ad801d04ee1e240c38d1b1ea9007612b8b770276346c4c48789021a34e40a48a008027007c12b800f002e0154033801313f60074427806d018a05f405180951a9a04aa00ec01700963d6c5bb813b1a36054c4c44013802e02b400f8257001e015411f8067001a0074627802116ee346c687898900261e24089827b01fa03141e3804b1d3e275a010c017189e007c12b800f00aa09dc2c687891a3633340f9401f801e005c6b9801919ca161c00f84751c0211644fd4017802e0cb478a80d503260084070847500d2359a010c00f052e005c00fc12b03622e1a00dc1b10065006611a8020802f0a5c11f801b003e00640e081970046347412d8b03006a06d4004801707ea114c0ba8ce1170900d60cb8c6b02ad00ce42789191222078c3f84019852e08fc0338291023e0062011c235001e0a5c010c07b1775007e00d8297001e08fc03382a301e603c408f813f0032371c0cb8dc91c9627ec010401b852e003c11f85110a86007c6e381971b920a141d58dc50036023c005813f09fe008200fc29700ce096c00f80231c521cb4731828b023634e434c40238166015c282401f846a00ac714401b801e151406385430a72143c2888297047e07046e381971b920a2414283ab1b8a01fc04780930636006c1fa801f1ade00840ed8009009100860608bbb054208c43e3401f9b8a01fc6e48dc70382019c660813509fe3ad40b5823703f1006e06f85d1026900667148e630519005e06f823f1982065c2298c37033d004602a818706762d92007c01704ae005c12a800f0a1e150c019400f8022006c00f801705320a5c01183070032110c0078021006614541dc83fb033a033c32b4033802e0a6414b8023009601b400c8015003e110c00d8011001e08fc05487891c6200e409c89288043004400f801705320a5c0118307003210f400781cb0042087c11c81f28047006400f84430036005c1c483830066150c011403385320a5c11a837f00ce00cc10382771b921e240f9801501d60934140835309661caa019c23500ce13b41118b768047005c14c8019003e0e240088297046a10f400d800f03960084011821f08b621c477e81f2804708d40338741038a2dda010c499092a09dc28a88d10679007e00d8011001e098200dc017052e0044007858b00c202cc627808919ca01f400581408033005c14c829700220ff41ff839d13cd004e0b380e10025005e00c825b002e0044007801b0c9e00641238cdf04a2332c0a88824802f0044007801b0c9e006400f8017048e337c128814f02a2008405b882480432d3c5a6832113f9007e008800f0036193c00c8443002e04d469c80dc8037019c0308019192e070471c811f051500666b98017841e00440078bd91ae22f7a008c0170022045c00b82970022))) (q (q (ReplayFast.packedGroup 5 0x152c0d5860f0af618242d6801e8037006c011800701c2006422a806719e604c200dc01b000d008e01180070032014c07081b5100a004403381b30042152c30985cb04c603dc16440238046001a010caf3016a1e62003c00700ce00843aa87b50a9a184c2e586b1161d004e0018074800300040098067002e000c013899b14aa2234014801500a205f416585c70b4a06c473240298026009c4aa83ef132d009e014829d004e000c0008067129e004433e8ad1012a2542014c0270e22009c008802700061e140be806701320ac416585c70b2a005c01380510222039c4a483e701d1009e08183f1004a0fb400b8187013a18ec38a4025992e3394685810e800300040098025126624c40138856804b000411a80130052222c434888d045a0092014c013000208d4001801700ce00a44d3820314aa265c4aa8caf01ae0bcc1f0837f1eb60cd2014c0010052009e1168026805326541f68952804f000411a800300ce0264013802907da1e144008dff0312074c5a18c8d133d00a63cd81711321009e700817b177609640134025802e0fc455f8c97020e1b82000c013000200244cb40138006001c00980210f39004e0098023800a0062009c0130032000c0118024804f03a4286892a8047019c04c851f0006008c3ce875101c206ac0a34023804208b407081ab002e019c04c851f0a96183c30985a70b96077c70580510dc2008c06b8868804b019c04c888b045204f43d0402398fe215a010c02304be001c010885a80470084008802104be001c03388a1004621ec3e98afb0dca0fbc448402384be001c010801104be152400b83e50dca0a7c7ad88888043149412f80070a96184c2e5822900ce1ac4164401d90fe25ca00bc01700420fcc010801707ce031c02a800300ce0074093890d10921fac3b5817d033500860108017024e045400b402191e6007600e8067000621443b9822916961fca00ec021018200740018749053618da010c01d002e00040958021012a000c14d402180061d2200ec017037a00740958001018212fc5c5822d0bf616942f081d9192a06ac2238474803b139c60585dd0b6605e43e34019800600c200bc003002e00c400e8018803f2e2c6468b1c803b005c00180e1035600743a48525000a03040778c170972182475a85ad0201007600b801d01820016001815d0009007600e80e10356019c00187730a4a051a00ec0e10356147c0a34019800617b200bc06700061292007c02b0655001600080670006139400b8455031e35346808a4704920c3c25c801915e6007400788a910a21d746388b3d037a22c47998607053e096415c8a2b15e20c142d98105005e) (ReplayFast.packedGroup 4 0xbac3748b7d1b7a015422d8870801f005c12083391b060e641ab8f6d003a042c374858b0156003c16e804d01f62dda013c04900960ce47b8801a803f008c00f81e30021008e00d804b005a009a00ec3151a822f02002c01b009600b425c830d0009006e00e8045007a03a41798bad00020e7c6bd801b093a013c50e8055065227fc1578042803b001c00d803d01d201140278003008600c42dd820b0b6a015c00085dd01be08aa00dc0670051000601a803b00720fbc00a817d007600e4033801b0002008c2dd8003006d0016002801c800f00140034015800a005202bc00502cd0156002806c80a70014499404f800a20a2025c00512a901260028924808f00143004045800a265a021c00511310106002877e807f0014494403d800a24ea01dc005115900e60028972806f00143df4035800a26ca019c0050f1900c600287ae805f00144a34029800a26da013c00512f1008e0028834804300143fe401f800a203200dc005139100660028976800f227c0338001137e20b400c8987045214a42098007073e25aa003c8430b8a16f42058137000d006641689bf135a27d409b88430b8a16f4003cc6f00061eca002c0030036001c070801908aa00145da801f10c208d411482551775007e003801900363404029888701c2019c0da81b30042)) (q (ReplayFast.packedGroup 3 0x564005800300ce001c0048437000a292a005c00300ce0af45e8400987e60002003c02b00020a74627800b00b601f409f8013000e022402c858b0006019c15e82630c8d001e03383e30006011c15e83e5002a0a7c0128a3f000b014400b40018012001c01f801b00a6000400283ef00060054020830b00410026000801b07de019c0018047057a005c00380151eb601d40288a3e800f00041f0801a800b006c029802d005d000600d8001000e002402480050046000c00881890065000600680010362007a006c0490036119c013801900960ce4011800f06fe0e2c00e8d8700de003421e84090a2a21c200ec33908ce) (ReplayFast.packedGroup 1 0x38001000a000a000c00101d1000e0098002800300040818002800f000414e8002800b0f9c0004003800602bc5e8800300ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23742 : (runProg 6 (evenMask 217) (s23742,get4 s23742 0) p23742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h46 h52 h64 h84 h90 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s23742 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5543 u42 42) u45 45) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R Z6777 u52 52) u116 116),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z2332,(R (R Z7810 u52 52) u116 116),Z2332,Z2332⟩,Z3833⟩,⟨⟨(R u71 Z322 71),(R Z5622 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z6920,Z1381,Z1381⟩,(R Z2634 u52 52),(R (R Z4514 u38 38) u42 42)⟩,⟨⟨Z544,(R Z5695 u100 100),Z544,Z544⟩,⟨(R Z1762 u100 100),(R Z7132 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2927 u116 116) u118 118),(R Z4846 u100 100)⟩,⟨⟨Z802,(R Z5792 u45 45),Z802,Z802⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z7520 u52 52) u116 116),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3341,(R Z5463 u38 38)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5566 u48 48) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z6810,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2433,Z3883⟩,⟨⟨(R u7 Z342 7),(R Z5642 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R (R Z6957 u52 52) u116 116),Z1461,Z1461⟩,Z2719,Z4687⟩,⟨⟨(R u108 Z582 108),(R (R Z5713 u38 38) u42 42),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1822,(R Z7238 u28 28),Z1822,Z1822⟩,(R u57 Z3020 57),(R Z4884 u48 48)⟩,⟨⟨(R u65 Z851 65),(R Z5830 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),Z7607,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3508,(R Z5485 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5589 u96 96) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6840 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2489,Z4044⟩,⟨⟨(R u65 Z418 65),(R (R Z5661 u38 38) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z7036 u52 52) u116 116),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2836,Z4812⟩,⟨⟨(R Z647 u78 78),(R Z5742 u38 38),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1914,Z7298,Z1914,Z1914⟩,(R u121 Z3058 121),(R Z5425 u93 93)⟩,⟨⟨Z943,Z5864,Z943,Z943⟩,⟨Z2209,Z7707,Z2209,Z2209⟩,Z3613,Z5505⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5605 u38 38) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R (R Z6876 u52 52) u116 116),Z1355,Z1355⟩,(R u121 Z2550 121),(R Z4420 u93 93)⟩,⟨⟨(R u90 Z486 90),(R Z5678 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1698 65),Z7073,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2868,(R (R Z4830 u45 45) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z5772 u42 42) u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R Z7446 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3254,(R (R Z5444 u42 42) u100 100)⟩,⟨⟨Z1023,Z6726,Z1023,Z1023⟩,⟨(R u108 Z2269 108),(R Z7753 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3778,(R (R (R Z5522 u42 42) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5547 u42 42) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z6784,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7848 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3859⟩,⟨⟨(R u71 Z327 71),(R (R Z5628 u45 45) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,Z6925,Z1387,Z1387⟩,Z2652,(R Z4552 u38 38)⟩,⟨⟨Z548,(R Z5699 u100 100),Z548,Z548⟩,⟨Z1773,(R (R Z7156 u52 52) u116 116),Z1773,Z1773⟩,(R u57 Z2941 57),(R (R Z4852 u38 38) u48 48)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5808,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2070,(R (R Z7537 u52 52) u116 116),Z2070,Z2070⟩,Z3386,(R Z5467 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5570 u48 48) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 (R u20 Z1193 20) 22),Z6815,(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,Z2441,(R Z3947 u48 48)⟩,⟨⟨(R u71 Z362 71),(R Z5646 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6982 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),Z4716⟩,⟨⟨(R u108 Z587 108),(R Z5723 u38 38),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1871,(R Z7254 u28 28),Z1871,Z1871⟩,(R u57 Z3030 57),Z4892⟩,⟨⟨Z859,(R Z5836 u45 45),Z859,Z859⟩,⟨(R u121 Z2125 121),(R (R Z7625 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3515,(R Z5489 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5593 u96 96) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6845 u28 28),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u57 Z2509 57),(R Z4340 u45 45)⟩,⟨⟨(R u65 Z427 65),(R (R Z5666 u42 42) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7054,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2853,(R (R Z4816 u42 42) u93 93)⟩,⟨⟨(R u14 Z653 14),(R (R Z5753 u42 42) u45 45),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1922,(R Z7343 u28 28),Z1922,Z1922⟩,Z3071,(R (R Z5431 u96 96) u100 100)⟩,⟨⟨(R Z966 u84 84),Z5871,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2220 108),(R (R Z7725 u52 52) u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3617,(R (R (R Z5510 u38 38) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5609 u42 42) u45 45) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),Z6888,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4442 u48 48) u96 96)⟩,⟨⟨Z514,(R (R Z5683 u45 45) u100 100),Z514,Z514⟩,⟨(R u65 Z1704 65),(R (R Z7080 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2874,(R Z4834 u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5776 u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1997 7),Z7465,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3259 u125 125) u128 128),(R Z5448 u100 100)⟩,⟨⟨(R Z1072 u86 86),Z6733,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2275 108),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3786,(R (R Z5526 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5551 u45 45) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),Z6790,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2347 u125 125),Z3863⟩,⟨⟨(R u71 Z331 71),(R (R Z5632 u48 48) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z6934,Z1391,Z1391⟩,Z2658,(R Z4590 u45 45)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5703 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1805,(R (R Z7172 u52 52) u116 116),Z1805,Z1805⟩,(R u121 Z2956 121),(R (R Z4860 u42 42) u45 45)⟩,⟨⟨(R u1 Z823 1),(R (R Z5818 u45 45) u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2077 u100 100),(R (R Z7566 u52 52) u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3427,(R Z5474 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5579 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1200 20),(R (R Z6827 u52 52) u116 116),(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2448,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z366 71),(R Z5650 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1560,(R Z6993 u28 28),Z1560,Z1560⟩,(R (R Z2767 u118 118) u125 125),(R Z4799 u93 93)⟩,⟨⟨(R u108 Z591 108),(R (R Z5729 u38 38) u45 45),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1899,(R (R Z7270 u52 52) u116 116),Z1899,Z1899⟩,(R u57 Z3034 57),Z4901⟩,⟨⟨(R u22 (R u20 Z877 20) 22),(R Z5846 u48 48),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u108 Z2164 108),(R (R Z7671 u52 52) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3534,(R Z5493 u48 48)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5597 u96 96) u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6851,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u57 Z2522 57),Z4356⟩,⟨⟨Z436,(R (R Z5670 u42 42) u100 100),Z436,Z436⟩,⟨(R u1 Z1663 1),Z7059,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2857,(R Z4821 u93 93)⟩,⟨⟨(R u14 Z663 14),(R (R Z5763 u42 42) u45 45),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1957,(R Z7359 u28 28),Z1957,Z1957⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5435 u45 45) u96 96)⟩,⟨⟨(R u20 Z971 20),Z6715,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u108 Z2224 108),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3645,(R (R (R Z5514 u48 48) u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z5613 u42 42) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1372,Z6894,Z1372,Z1372⟩,Z2596,(R Z4459 u96 96)⟩,⟨⟨Z522,(R (R Z5687 u48 48) u100 100),Z522,Z522⟩,⟨Z1746,(R (R Z7105 u52 52) u116 116),Z1746,Z1746⟩,Z2878,(R (R Z4838 u38 38) u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5783 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2013 71),(R (R Z7488 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3319,(R Z5452 u100 100)⟩,⟨⟨(R u22 Z1079 22),Z6749,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u108 Z2284 108),Z7771,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3803,(R (R Z5530 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R (R Z6804 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2429,Z3875⟩,⟨⟨(R u7 Z336 7),(R (R Z5636 u48 48) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),Z6939,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2662 u116 116),(R Z4644 u45 45)⟩,⟨⟨Z578,(R Z5707 u100 100),Z578,Z578⟩,⟨(R Z1815 u100 100),(R (R Z7200 u52 52) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2963 121),(R Z4879 u45 45)⟩,⟨⟨(R u65 Z843 65),(R (R Z5822 u45 45) u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2082 u100 100),(R (R Z7586 u52 52) u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3469,Z5480⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5585 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6832,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2452,(R Z4022 u48 48)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5655 u38 38) u45 45) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1598,(R (R Z7007 u52 52) u116 116),Z1598,Z1598⟩,Z2825,(R Z4803 u42 42)⟩,⟨⟨(R u14 Z602 14),(R (R Z5735 u38 38) u48 48),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1905,Z7293,Z1905,Z1905⟩,(R u121 Z3048 121),(R (R Z5420 u38 38) u93 93)⟩,⟨⟨Z917,Z5855,Z917,Z917⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7688 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3579,Z5501⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z5601 u38 38) u48 48) u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u90 Z1328 90),(R (R Z6861 u52 52) u116 116),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u121 Z2542 121),(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u90 Z476 90),(R Z5674 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1689 65),Z7068,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2862,(R Z4825 u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z5768 u42 42) u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7434 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3231,(R Z5439 u96 96)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6720,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2230,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2230,Z2230⟩,Z3696,(R (R Z5518 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5617 u45 45) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,Z6909,Z1376,Z1376⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4472 u38 38) u100 100)⟩,⟨⟨Z538,(R (R Z5691 u48 48) u100 100),Z538,Z538⟩,⟨Z1758,(R (R Z7126 u52 52) u116 116),Z1758,Z1758⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4842 u48 48) u100 100)⟩,⟨⟨Z754,(R Z5788 u42 42),Z754,Z754⟩,⟨(R u71 Z2021 71),(R (R Z7510 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3333,(R (R Z5457 u38 38) u48 48)⟩,⟨⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z6764,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u108 Z2291 108),(R (R Z7789 u52 52) u116 116),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3827,(R (R (R Z5535 u38 38) u48 48) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5544 u42 42) u48 48) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z6780,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2334,(R (R Z7815 u52 52) u116 116),Z2334,Z2334⟩,Z3835⟩,⟨⟨(R u71 Z324 71),(R Z5623 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z6922 u28 28),Z1384,Z1384⟩,(R Z2635 u52 52),(R (R Z4516 u38 38) u42 42)⟩,⟨⟨Z545,(R Z5696 u100 100),Z545,Z545⟩,⟨(R Z1764 u100 100),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2928 u118 118) u128 128),(R Z4847 u100 100)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5793 u45 45),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2058,(R Z7522 u28 28),Z2058,Z2058⟩,Z3382,(R Z5464 u42 42)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5567 u48 48) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z6811,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2435,Z3886⟩,⟨⟨(R u7 Z343 7),(R Z5643 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6962,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2735,Z4691⟩,⟨⟨Z583,(R (R Z5714 u38 38) u42 42),Z583,Z583⟩,⟨Z1825,(R (R Z7246 u52 52) u116 116),Z1825,Z1825⟩,(R u57 Z3021 57),(R Z4885 u48 48)⟩,⟨⟨(R u65 Z853 65),(R Z5831 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R (R Z7610 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3509,(R Z5486 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5590 u45 45) u96 96) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6841 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u108 Z2498 108),Z4046⟩,⟨⟨(R u65 Z421 65),(R (R Z5663 u42 42) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u96 96),Z7037,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2837,(R (R Z4813 u93 93) u96 96)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5745 u38 38),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1919,Z7299,Z1919,Z1919⟩,(R u121 Z3059 121),(R Z5426 u93 93)⟩,⟨⟨Z958,Z5866,Z958,Z958⟩,⟨(R u108 Z2216 108),(R (R Z7710 u52 52) u116 116),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3614,Z5507⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5606 u38 38) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R (R Z6881 u52 52) u116 116),Z1358,Z1358⟩,(R u121 Z2551 121),(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R Z488 u78 78),(R Z5679 u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1700 65),Z7074,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2869,(R (R Z4831 u48 48) u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z5773 u42 42) u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1990 7),(R Z7450 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3255,(R Z5445 u100 100)⟩,⟨⟨(R u22 Z1032 22),Z6728,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u108 Z2271 108),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3780,(R (R Z5523 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5548 u42 42) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),Z6785,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2344 u110 110) u125 125),Z3860⟩,⟨⟨(R u71 Z328 71),(R (R Z5629 u45 45) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,Z6927,Z1388,Z1388⟩,Z2655,(R Z4554 u42 42)⟩,⟨⟨Z551,(R Z5700 u100 100),Z551,Z551⟩,⟨Z1787,(R (R Z7161 u52 52) u116 116),Z1787,Z1787⟩,(R u57 Z2946 57),(R Z4853 u38 38)⟩,⟨⟨(R Z809 u96 96),Z5809,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2071,Z7547,Z2071,Z2071⟩,Z3390,(R Z5470 u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5571 u48 48) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u20 Z1194 20) 22),(R (R Z6816 u52 52) u116 116),(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,Z2443,Z3991⟩,⟨⟨(R u71 Z363 71),(R Z5647 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z6983,Z1553,Z1553⟩,Z2757,Z4723⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u57 Z3031 57),Z4895⟩,⟨⟨Z864,(R Z5837 u45 45),Z864,Z864⟩,⟨(R u121 Z2126 121),Z7634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3527,(R Z5490 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5594 u96 96) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u57 Z2512 57),(R Z4342 u48 48)⟩,⟨⟨(R u65 Z428 65),(R (R Z5667 u42 42) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7055,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2854,(R (R Z4818 u45 45) u93 93)⟩,⟨⟨(R u14 Z654 14),(R Z5758 u42 42),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1923,(R Z7353 u28 28),Z1923,Z1923⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5432 u38 38) u96 96)⟩,⟨⟨(R Z967 u84 84),Z5872,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2221 108),(R (R Z7730 u52 52) u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3619,(R (R (R Z5511 u42 42) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5610 u42 42) u48 48) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),Z6889,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4443 u48 48) u96 96)⟩,⟨⟨Z515,(R (R Z5684 u45 45) u100 100),Z515,Z515⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,Z2875,(R Z4835 u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z5777 u42 42),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2007 71),(R (R Z7466 u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3260 u125 125) u128 128),(R Z5449 u100 100)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z6738 u28 28),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u108 Z2278 108),(R Z7767 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3787,(R (R Z5527 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5552 u48 48) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R (R Z6791 u52 52) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3864⟩,⟨⟨(R u71 Z332 71),(R (R Z5633 u48 48) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z6936 u28 28),Z1392,Z1392⟩,Z2659,(R Z4592 u45 45)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5704 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1808,Z7173,Z1808,Z1808⟩,(R u121 Z2957 121),(R Z4866 u42 42)⟩,⟨⟨(R u1 Z825 1),(R (R Z5819 u45 45) u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2078 u100 100),(R (R Z7576 u52 52) u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3430,Z5476⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5580 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z6829 u28 28),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,Z2449,(R Z4004 u100 100)⟩,⟨⟨(R u71 Z367 71),(R Z5652 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1566,(R Z6994 u28 28),Z1566,Z1566⟩,(R (R Z2769 u118 118) u125 125),(R Z4800 u96 96)⟩,⟨⟨(R u108 Z592 108),(R (R Z5730 u38 38) u45 45),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1900,(R (R Z7285 u52 52) u116 116),Z1900,Z1900⟩,(R u121 Z3045 121),Z4902⟩,⟨⟨(R u90 Z899 90),(R Z5848 u48 48),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z2166 108),(R (R Z7680 u52 52) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3572,Z5497⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5598 u38 38) u42 42) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1322 90),(R (R Z6854 u52 52) u116 116),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u121 Z2535 121),Z4364⟩,⟨⟨Z440,(R (R Z5671 u42 42) u100 100),Z440,Z440⟩,⟨(R u1 Z1672 1),Z7060,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2858,(R Z4822 u93 93)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z5765 u42 42) u45 45),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1963,(R (R (R Z7360 u28 28) u52 52) u116 116),Z1963,Z1963⟩,(R u108 Z3107 108),(R (R Z5436 u48 48) u96 96)⟩,⟨⟨(R u20 Z973 20),Z6716,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z2225 108),(R Z7741 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3647,(R (R Z5515 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5614 u42 42) u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1373,(R (R Z6899 u52 52) u116 116),Z1373,Z1373⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4463 u96 96)⟩,⟨⟨Z525,(R (R Z5688 u48 48) u100 100),Z525,Z525⟩,⟨Z1755,(R (R Z7116 u52 52) u116 116),Z1755,Z1755⟩,Z2888,(R (R Z4839 u42 42) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5784 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2016 71),(R Z7491 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3321,(R Z5453 u100 100)⟩,⟨⟨(R u22 Z1082 22),(R Z6754 u28 28),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2287 108),(R (R Z7774 u52 52) u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3805,(R (R Z5531 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5563 u45 45) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z6807,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2430,Z3880⟩,⟨⟨(R u7 Z337 7),(R (R Z5637 u48 48) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1430,Z6941,Z1430,Z1430⟩,(R Z2663 u116 116),(R Z4654 u48 48)⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1816 u100 100),Z7202,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4881 u45 45)⟩,⟨⟨(R u65 Z845 65),(R Z5826 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2083,(R Z7590 u28 28),Z2083,Z2083⟩,Z3471,(R (R Z5481 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5586 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z6834,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2453,Z4030⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5656 u38 38) u48 48) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z7014 u52 52) u116 116),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2826,Z4807⟩,⟨⟨(R u14 Z605 14),(R (R Z5736 u38 38) u48 48),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1908,Z7294,Z1908,Z1908⟩,(R u121 Z3055 121),(R (R Z5421 u42 42) u93 93)⟩,⟨⟨(R u20 Z919 20),Z5858,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2189,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2189,Z2189⟩,Z3589,Z5502⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5602 u38 38) u96 96),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z6867 u52 52) u116 116),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R u121 Z2544 121),(R Z4399 u93 93)⟩,⟨⟨(R u90 Z480 90),(R Z5675 u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1692 65),Z7069,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2864,(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5769 u42 42) u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7442 u52 52) u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3232 u61 61) u64 64),(R Z5441 u96 96)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z6721 u28 28),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2232,(R Z7749 u28 28),Z2232,Z2232⟩,Z3757,(R (R Z5519 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5619 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1377,(R (R Z6915 u52 52) u116 116),Z1377,Z1377⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4474 u42 42) u100 100)⟩,⟨⟨Z540,(R (R Z5692 u48 48) u100 100),Z540,Z540⟩,⟨(R Z1759 u100 100),(R Z7128 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2914,(R Z4843 u100 100)⟩,⟨⟨Z758,(R (R Z5789 u45 45) u48 48),Z758,Z758⟩,⟨(R u71 Z2022 71),(R Z7512 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335,(R Z5458 u38 38)⟩,⟨⟨(R (R u22 Z1099 22) u54 54),Z6766,(R (R u22 Z1099 22) u54 54),(R (R u22 Z1099 22) u54 54)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z7800,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3828,(R (R Z5536 u38 38) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5545 u42 42) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),Z6782,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R (R Z7825 u52 52) u116 116),Z2336,Z2336⟩,Z3854⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5625 u45 45) u48 48) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,Z6923,Z1385,Z1385⟩,(R Z2637 u52 52),(R (R Z4526 u38 38) u48 48)⟩,⟨⟨Z546,(R Z5697 u100 100),Z546,Z546⟩,⟨Z1768,(R (R Z7143 u52 52) u116 116),Z1768,Z1768⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4848 u100 100)⟩,⟨⟨(R Z806 u78 78),(R Z5795 u45 45),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2059,(R Z7524 u28 28),Z2059,Z2059⟩,Z3384,(R (R Z5465 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5568 u48 48) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),Z6812,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2437,Z3895⟩,⟨⟨(R u7 Z344 7),(R Z5644 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6969 u52 52) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2740 u54 54) u61 61),Z4704⟩,⟨⟨(R u108 Z585 108),(R (R Z5715 u38 38) u42 42),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1831,(R Z7248 u28 28),Z1831,Z1831⟩,(R u57 Z3022 57),(R Z4887 u48 48)⟩,⟨⟨(R u65 Z854 65),(R Z5833 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2121 121),Z7613,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3510,(R Z5487 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5591 u48 48) u96 96) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6842 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2504 u110 110) u128 128),Z4047⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5664 u42 42) u45 45) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u93 93),(R Z7043 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2838,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5746 u38 38),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1920,Z7300,Z1920,Z1920⟩,(R u121 Z3060 121),(R Z5427 u93 93)⟩,⟨⟨Z961,Z5868,Z961,Z961⟩,⟨(R u108 Z2217 108),Z7713,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3615,Z5508⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5607 u38 38) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1361,(R (R Z6883 u52 52) u116 116),Z1361,Z1361⟩,Z2556,(R (R Z4431 u42 42) u96 96)⟩,⟨⟨Z493,(R (R (R Z5680 u45 45) u48 48) u100 100),Z493,Z493⟩,⟨(R u65 Z1701 65),Z7075,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2872,(R Z4832 u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z5774 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1993 7),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257,(R (R Z5446 u45 45) u100 100)⟩,⟨⟨Z1062,(R (R Z6729 u52 52) u116 116),Z1062,Z1062⟩,⟨(R u108 Z2272 108),(R Z7760 u28 28),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3783,(R (R (R Z5524 u45 45) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5549 u42 42) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),Z6786,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2345 u110 110) u125 125),Z3861⟩,⟨⟨(R u71 Z329 71),(R (R Z5630 u45 45) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,Z6932,Z1389,Z1389⟩,Z2656,(R (R Z4562 u42 42) u48 48)⟩,⟨⟨Z557,(R Z5701 u100 100),Z557,Z557⟩,⟨Z1790,(R (R Z7165 u52 52) u116 116),Z1790,Z1790⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4857 u38 38)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5810,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2072,(R (R Z7550 u52 52) u116 116),Z2072,Z2072⟩,Z3424,(R Z5471 u42 42)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5575 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 (R u20 Z1195 20) 22),Z6817,(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,Z2444,Z3992⟩,⟨⟨(R u71 Z364 71),(R Z5648 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R (R Z6990 u52 52) u116 116),Z1554,Z1554⟩,Z2761,Z4731⟩,⟨⟨Z589,(R (R Z5726 u38 38) u45 45),Z589,Z589⟩,⟨(R Z1894 u38 38),(R Z7256 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3032 57),Z4898⟩,⟨⟨(R u22 (R u20 Z865 20) 22),(R Z5841 u48 48),(R u22 (R u20 Z865 20) 22),(R u22 (R u20 Z865 20) 22)⟩,⟨(R u121 Z2128 121),(R (R Z7641 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3528,(R Z5491 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5595 u96 96) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z1317 90),Z6848,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u57 Z2518 57),(R Z4343 u48 48)⟩,⟨⟨(R u65 Z430 65),(R (R Z5668 u42 42) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7056,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2855,(R (R Z4819 u48 48) u93 93)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1951,(R Z7354 u28 28),Z1951,Z1951⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5433 u42 42) u96 96)⟩,⟨⟨(R Z968 u84 84),Z6713,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z2222 108),(R (R Z7732 u52 52) u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3620,(R (R Z5512 u93 93) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5611 u42 42) u96 96),Z247,Z247⟩,⟨Z1369,(R Z6891 u28 28),Z1369,Z1369⟩,(R (R Z2585 u54 54) u58 58),(R Z4447 u96 96)⟩,⟨⟨Z518,(R (R Z5685 u45 45) u100 100),Z518,Z518⟩,⟨Z1743,(R (R Z7093 u52 52) u116 116),Z1743,Z1743⟩,Z2876,(R Z4836 u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5778 u42 42),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2010 71),(R (R Z7472 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3261 u125 125) u128 128),(R Z5450 u100 100)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z6745,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u108 Z2280 108),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3789,(R (R Z5528 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5556 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z6796 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2426 u48 48),Z3866⟩,⟨⟨(R u71 Z333 71),(R (R Z5634 u48 48) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,Z6937,Z1393,Z1393⟩,(R Z2660 u116 116),(R Z4594 u48 48)⟩,⟨⟨Z573,(R Z5705 u100 100),Z573,Z573⟩,⟨(R Z1813 u100 100),(R (R Z7186 u52 52) u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2961 121),(R (R Z4876 u45 45) u48 48)⟩,⟨⟨(R u1 Z827 1),(R (R Z5820 u45 45) u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2079 u100 100),(R Z7578 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3434,Z5477⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5582 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z6830,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,Z2450,(R Z4010 u42 42)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5653 u38 38) u42 42) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1571,(R Z6998 u28 28),Z1571,Z1571⟩,(R (R Z2770 u118 118) u125 125),(R Z4801 u100 100)⟩,⟨⟨Z593,(R (R Z5731 u38 38) u45 45),Z593,Z593⟩,⟨Z1902,(R (R Z7290 u52 52) u116 116),Z1902,Z1902⟩,(R u121 Z3046 121),Z4903⟩,⟨⟨(R u90 Z910 90),(R Z5850 u48 48),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2171,(R (R Z7685 u52 52) u116 116),Z2171,Z2171⟩,Z3574,Z5498⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5599 u38 38) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6858,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R u121 Z2538 121),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u90 Z469 90),(R (R Z5672 u45 45) u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u1 Z1674 1),Z7061,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2859,(R Z4823 u93 93)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5766 u42 42) u45 45),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7409 u52 52) u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5437 u96 96)⟩,⟨⟨(R u20 Z976 20),Z6718,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2226,(R Z7743 u28 28),Z2226,Z2226⟩,Z3656,(R (R Z5516 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5615 u42 42) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1374,Z6901,Z1374,Z1374⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4464 u96 96)⟩,⟨⟨Z529,(R (R Z5689 u48 48) u100 100),Z529,Z529⟩,⟨Z1756,(R Z7118 u28 28),Z1756,Z1756⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4840 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5785 u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2018 71),Z7494,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3323,(R (R Z5454 u38 38) u42 42)⟩,⟨⟨(R u22 Z1088 22),Z6761,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7777,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3806,(R (R (R Z5532 u38 38) u42 42) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5564 u45 45) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z6808 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2431,Z3881⟩,⟨⟨(R u7 Z339 7),(R Z5639 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1436 90),(R (R Z6944 u52 52) u116 116),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R Z2664 u116 116),(R Z4666 u48 48)⟩,⟨⟨Z580,(R (R (R Z5710 u38 38) u42 42) u48 48),Z580,Z580⟩,⟨Z1817,(R (R Z7213 u52 52) u116 116),Z1817,Z1817⟩,Z3018,(R Z4882 u45 45)⟩,⟨⟨(R u65 Z847 65),(R Z5827 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2112 121),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3501,(R Z5482 u45 45)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5587 u38 38) u96 96) u100 100),Z87,Z87⟩,⟨(R u57 Z1248 57),(R (R Z6837 u52 52) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2485 108),Z4038⟩,⟨⟨(R u1 Z398 1),(R (R Z5657 u38 38) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z7020 u52 52) u116 116),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2827,Z4809⟩,⟨⟨Z638,(R (R Z5737 u38 38) u48 48),Z638,Z638⟩,⟨Z1909,Z7295,Z1909,Z1909⟩,(R u121 Z3056 121),(R (R Z5423 u45 45) u93 93)⟩,⟨⟨(R u20 Z926 20),Z5860,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2204,(R (R Z7703 u52 52) u116 116),Z2204,Z2204⟩,Z3591,Z5503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5603 u38 38) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6869,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u121 Z2547 121),(R Z4415 u93 93)⟩,⟨⟨Z481,(R Z5676 u100 100),Z481,Z481⟩,⟨(R u65 Z1694 65),Z7070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2865,(R (R Z4827 u38 38) u96 96)⟩,⟨⟨(R u7 Z719 7),(R (R Z5770 u42 42) u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1977,(R Z7444 u28 28),Z1977,Z1977⟩,(R (R Z3233 u61 61) u64 64),(R Z5442 u96 96)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z6723,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2234,(R Z7751 u28 28),Z2234,Z2234⟩,Z3775,(R (R Z5520 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5620 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,Z6918,Z1378,Z1378⟩,Z2613,(R (R Z4486 u48 48) u100 100)⟩,⟨⟨Z541,(R Z5693 u100 100),Z541,Z541⟩,⟨(R Z1760 u100 100),(R Z7129 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4844 u100 100)⟩,⟨⟨(R u14 Z770 14),(R Z5790 u45 45),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u71 Z2023 71),Z7513,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3337,(R Z5460 u38 38)⟩,⟨⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z6769 u28 28),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z7801 u52 52) u116 116),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3829,(R (R Z5540 u38 38) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5546 u42 42) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R Z6783 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2339,(R (R Z7846 u52 52) u116 116),Z2339,Z2339⟩,Z3858⟩,⟨⟨(R u71 Z326 71),(R (R Z5626 u45 45) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,Z6924,Z1386,Z1386⟩,Z2651,(R Z4548 u38 38)⟩,⟨⟨Z547,(R Z5698 u100 100),Z547,Z547⟩,⟨Z1770,(R (R Z7150 u52 52) u116 116),Z1770,Z1770⟩,(R u57 Z2939 57),(R Z4850 u38 38)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5805,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2064,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2064,Z2064⟩,Z3385,(R (R Z5466 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5569 u48 48) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z6813,Z1182,Z1182⟩,Z2439,(R Z3931 u38 38)⟩,⟨⟨(R u71 Z361 71),(R Z5645 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6980 u52 52) u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),Z4706⟩,⟨⟨Z586,(R (R Z5716 u38 38) u42 42),Z586,Z586⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7249 u28 28),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z3029 57),(R Z4888 u48 48)⟩,⟨⟨(R u65 Z856 65),(R Z5835 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2123 121),(R (R Z7616 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3512,(R Z5488 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5592 u96 96) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),(R Z6843 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2507,(R Z4316 u93 93)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5665 u42 42) u48 48) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,(R (R Z7051 u52 52) u116 116),Z1614,Z1614⟩,Z2852,(R (R Z4815 u38 38) u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5752 u38 38),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1921,Z7302,Z1921,Z1921⟩,Z3069,(R Z5429 u93 93)⟩,⟨⟨(R Z964 u84 84),Z5869,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2219 108),(R (R Z7716 u52 52) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3616,(R (R (R Z5509 u93 93) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5608 u42 42) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),Z6887,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2560,(R (R Z4440 u45 45) u96 96)⟩,⟨⟨Z503,(R (R Z5681 u45 45) u100 100),Z503,Z503⟩,⟨(R u65 Z1703 65),Z7077,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2873,(R Z4833 u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z5775 u42 42),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1995 7),(R (R Z7459 u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z5447 u48 48) u100 100)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z6732,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u108 Z2274 108),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3784,(R (R (R Z5525 u48 48) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5550 u42 42) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z6788,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2346 u110 110) u125 125),Z3862⟩,⟨⟨(R u71 Z330 71),(R (R Z5631 u45 45) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,Z6933,Z1390,Z1390⟩,Z2657,(R (R Z4564 u42 42) u48 48)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5702 u100 100),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1791,(R (R Z7170 u52 52) u116 116),Z1791,Z1791⟩,(R u121 Z2955 121),(R Z4858 u38 38)⟩,⟨⟨(R u1 Z814 1),Z5811,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2076,(R (R Z7559 u52 52) u116 116),Z2076,Z2076⟩,Z3425,(R Z5472 u42 42)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5576 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1197 22),Z6821,(R u22 Z1197 22),(R u22 Z1197 22)⟩,Z2446,(R Z3996 u93 93)⟩,⟨⟨(R u71 Z365 71),(R Z5649 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1557,(R Z6992 u28 28),Z1557,Z1557⟩,(R (R Z2766 u118 118) u125 125),Z4732⟩,⟨⟨(R u108 Z590 108),(R (R Z5727 u38 38) u45 45),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1898,(R (R Z7263 u52 52) u116 116),Z1898,Z1898⟩,(R u57 Z3033 57),Z4899⟩,⟨⟨(R u22 (R u20 Z876 20) 22),(R Z5845 u48 48),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨Z2131,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2131,Z2131⟩,Z3531,(R Z5492 u48 48)⟩⟩,⟨⟨⟨Z159,(R (R Z5596 u96 96) u100 100),Z159,Z159⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6849,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u57 Z2521 57),Z4354⟩,⟨⟨(R u65 Z431 65),(R (R Z5669 u42 42) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7058 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2856,(R Z4820 u93 93)⟩,⟨⟨(R u14 Z657 14),(R (R Z5762 u42 42) u45 45),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1954,(R Z7355 u28 28),Z1954,Z1954⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5434 u96 96)⟩,⟨⟨Z969,Z6714,Z969,Z969⟩,⟨(R u108 Z2223 108),(R Z7738 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3644,(R (R (R Z5513 u45 45) u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5612 u42 42) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1370,Z6892,Z1370,Z1370⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4450 u96 96)⟩,⟨⟨Z519,(R (R Z5686 u45 45) u100 100),Z519,Z519⟩,⟨Z1744,Z7100,Z1744,Z1744⟩,Z2877,(R Z4837 u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5781 u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2012 71),(R (R Z7486 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3263 u125 125),(R Z5451 u100 100)⟩,⟨⟨(R u22 Z1077 22),(R (R Z6746 u52 52) u116 116),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u108 Z2281 108),Z7769,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3801,(R (R Z5529 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5557 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),Z6801,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2428,Z3868⟩,⟨⟨(R u7 Z335 7),(R (R Z5635 u48 48) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1423 90),Z6938,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R Z2661 u116 116),(R Z4643 u45 45)⟩,⟨⟨(R u108 Z576 108),(R Z5706 u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1814 u100 100),(R Z7192 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2962 121),(R Z4878 u45 45)⟩,⟨⟨(R u65 Z840 65),(R (R Z5821 u45 45) u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2081 u100 100),Z7581,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3437,Z5479⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5583 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6831,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2451,Z4014⟩,⟨⟨(R u71 Z369 71),(R (R Z5654 u38 38) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1597,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1597,Z1597⟩,(R Z2771 u125 125),(R Z4802 u38 38)⟩,⟨⟨Z599,(R (R Z5732 u38 38) u48 48),Z599,Z599⟩,⟨Z1903,(R (R Z7292 u52 52) u116 116),Z1903,Z1903⟩,(R u121 Z3047 121),(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5852 u48 48),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 Z2177 108),(R (R Z7687 u52 52) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3575,Z5500⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5600 u38 38) u45 45) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6860,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u121 Z2541 121),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨Z470,(R (R Z5673 u48 48) u100 100),Z470,Z470⟩,⟨(R u1 Z1675 1),Z7063,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2860,(R Z4824 u93 93)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5767 u42 42) u45 45),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7421 u52 52) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3211,(R Z5438 u96 96)⟩,⟨⟨(R u20 Z982 20),Z6719,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2228,(R Z7745 u28 28),Z2228,Z2228⟩,Z3663,(R (R Z5517 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5616 u42 42) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,Z6908,Z1375,Z1375⟩,(R (R Z2610 u116 116) u122 122),(R Z4467 u96 96)⟩,⟨⟨Z535,(R (R Z5690 u48 48) u100 100),Z535,Z535⟩,⟨Z1757,Z7119,Z1757,Z1757⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4841 u45 45) u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5786 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2019 71),(R (R Z7499 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3328,(R (R Z5456 u38 38) u45 45)⟩,⟨⟨(R (R u22 Z1097 22) u30 30),(R (R Z6762 u52 52) u116 116),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z7780 u52 52) u116 116),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3823,(R (R (R Z5534 u38 38) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5565 u45 45) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z6809,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2432,Z3882⟩,⟨⟨(R u7 Z340 7),(R Z5641 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6950,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2665,(R Z4667 u48 48)⟩,⟨⟨(R u108 Z581 108),(R (R Z5711 u38 38) u42 42),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1819,(R (R Z7225 u52 52) u116 116),Z1819,Z1819⟩,(R u57 Z3019 57),(R Z4883 u48 48)⟩,⟨⟨(R u65 Z849 65),(R Z5828 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),(R (R Z7603 u52 52) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,(R Z5484 u45 45)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5588 u42 42) u96 96) u100 100),Z88,Z88⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6839 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u108 Z2487 108),Z4042⟩,⟨⟨(R u65 Z415 65),(R (R Z5659 u38 38) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z7034 u52 52) u116 116),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2830,Z4811⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5741 u38 38),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1911,(R Z7297 u28 28),Z1911,Z1911⟩,(R u121 Z3057 121),(R (R Z5424 u48 48) u93 93)⟩,⟨⟨Z935,Z5862,Z935,Z935⟩,⟨Z2207,Z7705,Z2207,Z2207⟩,Z3594,Z5504⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5604 u38 38) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R (R Z6872 u52 52) u116 116),Z1341,Z1341⟩,(R u121 Z2548 121),(R Z4416 u93 93)⟩,⟨⟨(R u90 Z482 90),(R Z5677 u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1695 65),(R Z7072 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2866,(R (R Z4828 u42 42) u96 96)⟩,⟨⟨(R u7 Z722 7),(R (R Z5771 u42 42) u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),(R Z7445 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5443 u38 38) u100 100)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6724,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2241,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2241,Z2241⟩,Z3776,(R (R (R Z5521 u38 38) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5621 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z6919,Z1379,Z1379⟩,Z2632,(R Z4510 u100 100)⟩,⟨⟨Z543,(R Z5694 u100 100),Z543,Z543⟩,⟨(R Z1761 u100 100),(R Z7130 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4845 u100 100)⟩,⟨⟨(R Z783 u48 48),(R Z5791 u45 45),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z2030,Z7515,Z2030,Z2030⟩,Z3339,(R Z5462 u38 38)⟩,⟨⟨(R (R (R u22 Z1101 22) u30 30) u54 54),Z6771,(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7809,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3830,(R (R Z5542 u42 42) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23742 ok23742)
