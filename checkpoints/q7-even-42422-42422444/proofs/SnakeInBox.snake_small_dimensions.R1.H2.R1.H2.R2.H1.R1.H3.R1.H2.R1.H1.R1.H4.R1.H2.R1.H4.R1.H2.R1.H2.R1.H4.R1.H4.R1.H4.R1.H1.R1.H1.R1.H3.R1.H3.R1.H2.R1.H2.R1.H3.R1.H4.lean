import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s30494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 1297071879269580816) (lf 9150404799263056248856) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1153027619828400288) (lf 1035937873914544200) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61030076801067) (lf 7674737338654227218470) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 110511187370117) (lf 1035922479140667403) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416589991) (lf 981890283426283564) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 1035953267077333092) (lf 114912455598217) (lf 114912455598217)) (lf 974899)) (node (node (lf 10805715081) (lf 1080969471201902603) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 1026940573888315444) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 909801897425715208) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 48930482233353) (lf 128657893703687) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 9150620988537844842550) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913024067) (lf 828753600967917590) (lf 6913024067) (lf 6913024067)) (lf 3424567))) (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 3422855203) (lf 8855337958876459368472) (lf 3422855203) (lf 3422855203)) (node (lf 55530236715075) (lf 128657893703766) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726117) (lf 891817192172601406) (lf 15906726117) (lf 15906726117))) (node (node (lf 3020038157) (lf 123157383012404) (lf 3020038157) (lf 3020038157)) (node (lf 1400875) (lf 1026940573351444524) (lf 1400875) (lf 1400875)) (node (lf 663627) (lf 7305577260705321746440) (lf 663627) (lf 663627)) (lf 8523800679)) (node (node (lf 14161191059) (lf 1053952273028038728) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8634112153373526245428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 7453151215494289850380) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 828750302635262088) (lf 1117018060974129252) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614297241) (lf 123158187917376) (lf 136901614297241) (lf 136901614297241)) (node (lf 195719848296484) (lf 891795195497594902) (lf 195719848296484) (lf 195719848296484)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 810731499300257803) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1053965468308422680) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 126458871365734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 7674737355146901635140) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 900819985864507399) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 981884786404933684) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 720650713075810312) (lf 6375989323) (lf 6375989323)) (lf 140754200477880)) (node (node (lf 10268876933) (lf 131948912230407) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 981894682143948854) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 7453250294686092181516) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 10738679948) (lf 128651921178730) (lf 10738679948) (lf 10738679948)) (node (lf 104465551409306) (lf 9150620994035402981440) (lf 104465551409306) (lf 104465551409306)) (node (lf 16040911047) (lf 747685504979615776) (lf 16040911047) (lf 16040911047)) (lf 3277145))) (node (node (node (lf 1105927) (lf 1116976279532273688) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 7379508371979579588652) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964745) (lf 128657491214442) (lf 48933166964745) (lf 48933166964745)) (lf 1076488969238724782)) (node (node (lf 7600842271574581133446) (lf 1116992771199516683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907596) (lf 981894682009731124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965263) (lf 891813890416492552) (lf 7583965263) (lf 7583965263)) (lf 3187075)) (node (node (lf 100615985504407) (lf 128657491050503) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 1035947773277290550) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269275294) (lf 828744804740546580) (lf 123160269275294) (lf 123160269275294)) (lf 3391789)) (node (node (lf 12819112095) (lf 7084360455804573614104) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 1117012567778066504) (lf 12819292319) (lf 12819292319)) (node (lf 16712081639) (lf 7674737337554715590692) (lf 16712081639) (lf 16712081639)) (lf 3424615)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1008911879848329240) (lf 10805780625) (lf 10805780625)) (node (lf 5033746499) (lf 9150666034429723279432) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 999890383050309670) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 13490135177) (lf 94567060717612) (lf 13490135177) (lf 13490135177)) (node (lf 1515687) (lf 8412616112101741101100) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 1053968765098475622) (lf 1663051) (lf 1663051)) (lf 2023651)) (node (node (lf 14027071633) (lf 105561572507659) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1117012566435889204) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1071931485487562760) (lf 1794259) (lf 1794259)) (lf 3244301)) (node (node (lf 84122774184073) (lf 131956428636171) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 1053942376819408950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 792716003695263766) (lf 15369789635) (lf 15369789635)) (lf 3309887))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 123155503562776) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1053967664244621398) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 107764488273988) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988677) (lf 1026919677798285323) (lf 11610988677) (lf 11610988677)) (node (lf 10994736874783047434250) (lf 1117012565899018284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 614413) (lf 6493929528659879837704) (lf 614413) (lf 614413)) (lf 7986798647)) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 8855491096656953032756) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 10671579283) (lf 1053968765702455398) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 1080969471202082880) (lf 16711622837) (lf 16711622837)) (node (lf 1062975421309026468) (lf 936831191771381782) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 900803497418096664) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 8634103130781108699160) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 15034171518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 936857580050448454) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 100064618528822) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 8855256909476329340980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 7231871349203642138632) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640414)) (node (node (lf 1482901) (lf 136347495612427) (lf 1482901) (lf 1482901)) (node (lf 12282405043) (lf 8633977046484216512566) (lf 12282405043) (lf 12282405043)) (node (lf 120410617757850) (lf 936849886958714892) (lf 120410617757850) (lf 120410617757850)) (lf 3162407)) (node (node (lf 2214846491) (lf 131950456062064) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 123158724788296) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 891813892027105312) (lf 131407143526599) (lf 131407143526599)) (lf 3244383))) (node (node (node (lf 581639) (lf 810742500255236140) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8486313016404165951532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 1035953273654001764) (lf 48933703852041) (lf 48933703852041)) (lf 202317723713584)) (node (node (lf 3288473613) (lf 105562176667712) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8633977045384704884788) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540187664) (lf 999900281473581064) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293443)) (node (node (lf 819742003801809030) (lf 131956025982987) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 99517749035156) (lf 119858982273078) (lf 99517749035156) (lf 99517749035156)) (node (lf 141302345490593) (lf 720657310145576980) (lf 141302345490593) (lf 141302345490593)) (lf 3178801)) (node (node (lf 14966579355) (lf 1008905282778464280) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 1053965471529648200) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892553) (lf 828755801064947750) (lf 1892553) (lf 1892553)) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 8855301930079440338968) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 125358956118102) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 936849889374634032) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 864790088797028363) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 9150485875051465343020) (lf 12416491657) (lf 12416491657)) (node (lf 129207314800843) (lf 5460866824533992112136) (lf 129207314800843) (lf 129207314800843)) (lf 1859763)) (node (node (lf 1543675923) (lf 109960491614280) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1053965470187470900) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 6051198665889813790732) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 88520954912905) (lf 15033491582) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 1008916280579260480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 101165136805910) (lf 15504007331) (lf 15504007331)) (lf 3440961))) (node (node (node (lf 1597587) (lf 105562176487435) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 83571340132376) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1080990361923141718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574827) (lf 111063023157322) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385041) (lf 1053941277911760948) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 1117015864433901612) (lf 129204227498147) (lf 129204227498147)) (node (lf 565261) (lf 7674521149379438624776) (lf 565261) (lf 565261)) (lf 16577781943)) (node (node (lf 29138736029715) (lf 14630838358) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 1080962875072053300) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215052822) (lf 6272586616372495335436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162395)) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 1035947773948379200) (lf 16711622809) (lf 16711622809)) (node (lf 65427854647335) (lf 1071939182068957206) (lf 65427854647335) (lf 65427854647335)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 83572212547608) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 8634112137980363456536) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278150) (lf 1117018066544164964) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090799) (lf 999913472794493008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 1026920777309929479) (lf 1433739) (lf 1433739)) (node (lf 130304007577771) (lf 981890283963154484) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 7305676339897124077576) (lf 16040730831) (lf 16040730831)) (lf 17249018097)) (node (node (lf 47830836387863) (lf 15034171399) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499315) (lf 119858981945398) (lf 1499315) (lf 1499315)) (node (lf 1576312102153994270) (lf 7674737324360576057356) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3309863)) (node (node (lf 2080595991) (lf 7379472332187444281368) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 1080973869248593992) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805726941351) (lf 1071957877122252832) (lf 135805726941351) (lf 135805726941351)) (lf 3514795))) (node (node (node (lf 1630343) (lf 900814488306286603) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 7379517379178834346028) (lf 11745419427) (lf 11745419427)) (node (lf 12101460473106039078920) (lf 1117019166458445926) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16175194321)) (node (node (lf 5435957257) (lf 119859653468224) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 119858847727668) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 855758701897170952) (lf 123709085524113) (lf 123709085524113)) (lf 3482023)) (node (node (lf 13745439023113) (lf 136354072559627) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 1080987068085960758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589668512) (lf 101165002588180) (lf 140752589668512) (lf 140752589668512)) (lf 3309873)) (node (node (lf 1318945) (lf 8855247886883911794712) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 8486529204579442917448) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040037) (lf 882806693175001126) (lf 2040037) (lf 2040037)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624741008) (lf 1008916277894905880) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235342531) (lf 136354072559702) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458493610) (lf 891809489148756016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 119858848129076) (lf 1269899) (lf 1269899)) (node (lf 1515697) (lf 1035922479141011500) (lf 1515697) (lf 1515697)) (node (lf 1053962173398212746) (lf 630578720528236552) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8523817079)) (node (node (lf 3422740499) (lf 123158725222472) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605713) (lf 8486529193584326639668) (lf 35737416605713) (lf 35737416605713)) (node (lf 14094467220) (lf 828743704692031500) (lf 14094467220) (lf 14094467220)) (lf 3195157)) (node (node (lf 720660063086346376) (lf 1035953265466703883) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288719513) (lf 8855337980866691924032) (lf 106115288719513) (lf 106115288719513)) (node (lf 195719848542276) (lf 855766398478565398) (lf 195719848542276) (lf 195719848542276)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 131950455947275) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 1080983767537811480) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834058006599) (lf 1117021358502264918) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856897071) (lf 7674737351848366751806) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647179) (lf 1116991672695062580) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (lf 25233924214)) (node (node (lf 1220755) (lf 125351037157387) (lf 1220755) (lf 1220755)) (node (lf 12953460881) (lf 8412580088802280210486) (lf 12953460881) (lf 12953460881)) (node (lf 66526426767385) (lf 7453205258689818394636) (lf 66526426767385) (lf 66526426767385)) (lf 3326235)) (node (node (lf 10805797005) (lf 126452293746699) (lf 10805797005) (lf 10805797005)) (node (lf 12752142506) (lf 119859653361728) (lf 12752142506) (lf 12752142506)) (node (lf 13208400242012120989734) (lf 8781559990880253329434) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342675))) (node (node (node (lf 11074183301) (lf 1026904286984699928) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 8855491081263790243864) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1117019166055792742) (lf 48933166964805) (lf 48933166964805)) (lf 1080995317913796782)) (node (node (lf 1695879) (lf 1053942377691824182) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 8633941016587685855284) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 7674638242969750470664) (lf 14966972615) (lf 14966972615)) (lf 17248952513)) (node (node (lf 84023517438318590189256710) (lf 125358956118023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 1053942375477067830) (lf 1466515) (lf 1466515)) (node (lf 123160269373646) (lf 8191264172823892541452) (lf 123160269373646) (lf 123160269373646)) (lf 3244331)) (node (node (lf 6375596055) (lf 8412490000317058220056) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 1026940575230492744) (lf 12953575599) (lf 12953575599)) (node (lf 16175128805) (lf 999887084515426336) (lf 16175128805) (lf 16175128805)) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 123156845395979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 8412535047308448284716) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 128657893867626) (lf 14027399367) (lf 14027399367)) (lf 17248952529)) (node (node (lf 9731940489) (lf 1026926274868150283) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1053941275965440052) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360086160) (lf 8781532959386884407304) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178761)) (node (node (lf 48929945346057) (lf 125359359058020) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 8855464076158700388406) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 828750302432985110) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 1297054836638023696) (lf 819738700836945944) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 869299194036617376) (lf 1026930674659786824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1974473) (lf 101166210547750) (lf 1974473) (lf 1974473)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 7379562404179991855128) (lf 10805829785) (lf 10805829785)) (node (lf 1597507) (lf 8855491107652069310536) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 891803991590617126) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13490004101) (lf 1053936877918584843) (lf 13490004101) (lf 13490004101)) (node (lf 11879637129) (lf 900814489246040108) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 8855491123045232099428) (lf 13490495625) (lf 13490495625)) (lf 811059)) (node (node (lf 11879456905) (lf 1116998269764829248) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1035947773143072820) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 936823495189987336) (lf 5839151171) (lf 5839151171)) (lf 3326217)) (node (node (lf 10330573015638421454868) (lf 128657893941354) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 100617327796375) (lf 1035927978309894198) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181459523) (lf 7305658333195195957270) (lf 7181459523) (lf 7181459523)) (lf 3522871))) (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 9150485864056349065240) (lf 2886000675) (lf 2886000675)) (node (lf 6778560579) (lf 136354475212886) (lf 6778560579) (lf 6778560579)) (node (lf 15906726061) (lf 104465953390654) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 123157382332427) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 1035947772606201900) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436432397) (lf 7674512142180183867400) (lf 5436432397) (lf 5436432397)) (lf 8523800663)) (node (node (lf 10403111059) (lf 1080973869248479239) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8855473082258443518004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 7674512144379207122956) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 1269787) (lf 1117018059967332363) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1026926274868330560) (lf 12953526453) (lf 12953526453)) (node (lf 15906676933) (lf 8191246163922941165590) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 819738704125280280) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 1117015863091724312) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 128657894621290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 891820484265033796) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 1008906384169156660) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (lf 2105581)) (node (node (lf 12147957909) (lf 131950455947350) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 1008916279908171830) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244874) (lf 828759097855049740) (lf 122060489244874) (lf 122060489244874)) (lf 3326241)) (node (node (lf 10335977612) (lf 128651317035019) (lf 10335977612) (lf 10335977612)) (node (lf 1564735) (lf 1035933475868033088) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 7453250305681208459296) (lf 16040911015) (lf 16040911015)) (lf 3342681))) (node (node (node (lf 73735) (lf 1116976279800709144) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 810742496698466348) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 1117024663613931632) (lf 48933703852101) (lf 48933703852101)) (lf 1974385)) (node (node (lf 1187857) (lf 100064618856502) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 1008916279773954100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 909828288926007304) (lf 62127843434569) (lf 62127843434569)) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 128657491050507) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347742228) (lf 1053962171786805302) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610177917086) (lf 675621313871790100) (lf 122610177917086) (lf 122610177917086)) (lf 3440941)) (node (node (lf 14966595743) (lf 7379508360984463310872) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 119860190232648) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1974503) (lf 891802892078989348) (lf 1974503) (lf 1974503)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 12953329817) (lf 8412580072309605793816) (lf 12953329817) (lf 12953329817)) (node (lf 5570650179) (lf 1080973870188331080) (lf 5570650179) (lf 5570650179)) (node (lf 1630361895557480490) (lf 101166478983210) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7379382255801213173892) (lf 94566456066059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368201) (lf 8486403088396713525292) (lf 1368201) (lf 1368201)) (node (lf 12175328513094792527882) (lf 9150666050922397696102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023635)) (node (node (lf 14027202705) (lf 109956934729735) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 119858848055348) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 5534689831825006821388) (lf 1728707) (lf 1728707)) (lf 3162383)) (node (node (lf 88520954929289) (lf 131956428857456) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 1080963974583681078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 855785094336987158) (lf 15369789603) (lf 15369789603)) (lf 3350935))) (node (node (node (lf 1335435) (lf 83571943604235) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 1026904284635775000) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 1080989262411497558) (lf 15369576645) (lf 15369576645)) (node (lf 1080994218402152620) (lf 936857586492899398) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774698310208405636) (lf 1035926877187244039) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468587) (lf 119858311184428) (lf 11745468587) (lf 11745468587)) (node (lf 663621) (lf 828744803935240200) (lf 663621) (lf 663621)) (lf 7986667575)) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 9150639001836842729524) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 7305586270103599759372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326231)) (node (node (lf 1302683) (lf 1053968763756265483) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 105561572687936) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 8191291199919214952470) (lf 1892455) (lf 1892455)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 900803493189845003) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 8855464059666025971736) (lf 125906229436579) (lf 125906229436579)) (node (lf 927851487757353094) (lf 1035953273251348580) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110621361574202983892762670) (lf 8191291226307494019142) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433745) (lf 119858981683211) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 819754096684089396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640382)) (node (node (lf 30238247673875) (lf 9060728918) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482931) (lf 8855337975369133785142) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 101164465717260) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 2214846487) (lf 136348502573176) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 1026930672914841672) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407143526567) (lf 909828290536620064) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 8633886968994110799916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460473106039095364) (lf 1080989269927788644) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 202317723467824)) (node (node (lf 5435957261) (lf 105558888153099) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8855337974269622157364) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 1071957875511640072) (lf 123709085573321) (lf 123709085573321)) (lf 3318163)) (node (node (lf 819742003734659206) (lf 131956026204272) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 1026943872557416502) (lf 1499191) (lf 1499191)) (node (lf 141302345375905) (lf 828753600833699860) (lf 141302345375905) (lf 141302345375905)) (lf 3211569)) (node (node (lf 12819095703) (lf 8412526029114077249560) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 1080987069293920328) (lf 175926223028256) (lf 175926223028256)) (node (lf 16712081637) (lf 828759099599880230) (lf 16712081637) (lf 16712081637)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 15101075617) (lf 9150449835259330035736) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 126458467762262) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 101166881636400) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 900818890580885556) (lf 352267) (lf 352267)) (node (lf 1515685) (lf 900814491930394668) (lf 1515685) (lf 1515685)) (node (lf 129207314768067) (lf 5903588682303826657288) (lf 129207314768067) (lf 129207314768067)) (lf 1728691)) (node (node (lf 1812111379) (lf 119860190306376) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 1080987067951743028) (lf 35737416622125) (lf 35737416622125)) (node (lf 14161584277) (lf 6124985642184786214924) (lf 14161584277) (lf 14161584277)) (lf 3293455)) (node (node (lf 101715631349909) (lf 15033417739) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719541) (lf 8412616123096857378880) (lf 106115288719541) (lf 106115288719541)) (node (lf 15772442819) (lf 999900282413105174) (lf 15772442819) (lf 15772442819)) (lf 3473729))) (node (node (node (lf 1597603) (lf 109960223064075) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 123159933288472) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 1117019159478976598) (lf 1630279) (lf 1630279)) (node (lf 62129856929871) (lf 114361558040656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647185) (lf 1053941275965161483) (lf 647185) (lf 647185)) (node (lf 15772000427) (lf 123156846067756) (lf 15772000427) (lf 15772000427)) (node (lf 1495239061718728716) (lf 675614716802023432) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 136356019617974)) (node (node (lf 29138736029701) (lf 14630436875) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686381) (lf 7379562420672666271798) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882121) (lf 7453178237092054122508) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 1794203) (lf 1117019159478976523) (lf 1794203) (lf 1794203)) (node (lf 9150449853405433594008) (lf 1053962172457893952) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13208400242012121219142) (lf 828753601236353050) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244369))) (node (node (node (lf 10000375941) (lf 119856968171527) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 8855473066865280729112) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 125358956331108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 1071971067906162768) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 1026920779659116598) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 1008911881727377460) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 7453250292487068925960) (lf 13893198023) (lf 13893198023)) (lf 17249018081)) (node (node (lf 47832447000599) (lf 15034171527) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 123157516828726) (lf 12282388643) (lf 12282388643)) (node (lf 1576329145188204574) (lf 891789697939456012) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3326247)) (node (node (lf 4228112411) (lf 774702704563159064) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 1117002666804428872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 882793493800976416) (lf 131407143297191) (lf 131407143297191)) (lf 3375461))) (node (node (node (lf 1122313) (lf 119858310512647) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 819749695953223724) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 126458870612070) (lf 114912455614661) (lf 114912455614661)) (lf 132507191877809)) (node (node (lf 3288604689) (lf 123158188318784) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 123157382610996) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 7305793433487435923464) (lf 132506252353681) (lf 132506252353681)) (lf 3514795)) (node (node (lf 48929945346069) (lf 136354072715384) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 123157517156406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564843680) (lf 7674737328758622568468) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375413)) (node (node (lf 35736342749209) (lf 9150395792063801491480) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389089) (lf 8634103157169387765832) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876169) (lf 891813892429758502) (lf 1876169) (lf 1876169)) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8412616101106624823320) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 14630764630) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 8191246178216592326704) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 119858847449099) (lf 1400971) (lf 1400971)) (node (lf 1450121) (lf 1053936877918928940) (lf 1450121) (lf 1450121)) (node (lf 1053962173196812426) (lf 5534689829625983565832) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8121147495)) (node (node (lf 5570224147) (lf 1026930675263766600) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 8634103146174271488052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1605780) (lf 7010429357724455305228) (lf 1605780) (lf 1605780)) (lf 3227925)) (node (node (lf 828750302635278484) (lf 1053967664244621323) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184567) (lf 9150485886046581620800) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848542244) (lf 882787996242837526) (lf 195719848542244) (lf 195719848542244)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 136348502523915) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 1117012564556840984) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687899719) (lf 128651317035094) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574799) (lf 8191246185913173721150) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385031) (lf 1116991671687872523) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 9150638997438796218412) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7231844327605877866504) (lf 6376005711) (lf 6376005711)) (lf 206716307161176)) (node (node (lf 12147925139) (lf 126452897726550) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 8633941017687197483062) (lf 16174817457) (lf 16174817457)) (node (lf 1549287205854838808) (lf 7453223273088327909388) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3178785)) (node (node (lf 10403094669) (lf 1080992560946429963) (lf 10403094669) (lf 10403094669)) (node (lf 12752142490) (lf 1026943873228505152) (lf 12752142490) (lf 12752142490)) (node (lf 16040911075) (lf 828753601639006240) (lf 16040911075) (lf 16040911075)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1035911486239457304) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 9150638986443679940632) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 126458467958886) (lf 40136939708425) (lf 40136939708425)) (lf 8855513644349823500462)) (node (node (lf 1433759) (lf 1080963973643681803) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 8855301945472603127860) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 792708307113869320) (lf 16040714439) (lf 16040714439)) (lf 17248821441)) (node (node (lf 84023517546408279848181766) (lf 125358956118027) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 1080963973643943990) (lf 1482805) (lf 1482805)) (node (lf 1008928926708908190) (lf 8781559983183671934988) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260715)) (node (node (lf 6375858207) (lf 8486276976612030644248) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 1035947774485250120) (lf 12953575583) (lf 12953575583)) (node (lf 16711999717) (lf 828753601907441700) (lf 16711999717) (lf 16711999717)) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 123156846174252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 8633895976193365557292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 1117024664016584816) (lf 114912455614601) (lf 114912455614601)) (lf 16174948529)) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1080962874132316212) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 7674737322161552801800) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211529)) (node (node (lf 18143619751945) (lf 125359358771211) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 1026920779055136822) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 7305631311597431685142) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 1297071879269629976) (lf 981884784525885464) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1153027620231119024) (lf 8634112164368642523208) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2040009) (lf 999900283486847014) (lf 2040009) (lf 2040009)) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 864774697110732824) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 9150639012831959007304) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 8191246172719034187814) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 110511187435657) (lf 1116987274648551468) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450151) (lf 981894681472860204) (lf 1450151) (lf 1450151)) (node (lf 14027399305) (lf 8855491124144743727206) (lf 14027399305) (lf 14027399305)) (lf 679987)) (node (node (lf 14026940553) (lf 1116998268757737483) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 1053962171652587572) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 8191291192222633558024) (lf 5839151123) (lf 5839151123)) (lf 3178765)) (node (node (lf 10330573015638421438472) (lf 128657893703691) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802505322647) (lf 8855491097756464660534) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 747680007421476886) (lf 15504023779) (lf 15504023779)) (lf 3244351))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 900803496814116888) (lf 3422871587) (lf 3422871587)) (node (lf 6778593349) (lf 15033417814) (lf 6778593349) (lf 6778593349)) (node (lf 16175177957) (lf 891820490707484740) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940485) (lf 123157383045172) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 1053962171115716652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614469) (lf 666607517547266056) (lf 614469) (lf 614469)) (lf 8523800631)) (node (node (lf 12013723795) (lf 1080973870792310856) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 9150620987438333214772) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 666609716570521612) (lf 52232641470535) (lf 52232641470535)) (lf 3227927)) (node (node (lf 1270031589404983306) (lf 125353386295396) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136902151184565) (lf 1035933474257289280) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369543845) (lf 8781541974282720559126) (lf 15369543845) (lf 15369543845)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 864774700399067160) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 123155503890456) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 131956429504624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324303) (lf 936856480538820676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 900819985864507403) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 8412535051706494795828) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 738665111585325064) (lf 6375989319) (lf 6375989319)) (lf 2097388)) (node (node (lf 12147925125) (lf 131948912230411) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 8412616117599299239990) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244826) (lf 7453277316283856453644) (lf 122060489244826) (lf 122060489244826)) (lf 3195173)) (node (node (lf 10738630796) (lf 1117024658043895920) (lf 10738630796) (lf 10738630796)) (node (lf 35738356211759) (lf 8855491103254022799424) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577781959) (lf 828759099197227040) (lf 16577781959) (lf 16577781959)) (lf 3162463))) (node (node (node (lf 188423) (lf 83571944439832) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 981883686356418604) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 131956026097776) (lf 44535120437257) (lf 44535120437257)) (lf 62129856716849)) (node (node (lf 1140957193) (lf 900825487650652224) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 8412616116499787612212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965257) (lf 936849886690279432) (lf 7583965257) (lf 7583965257)) (lf 3227907)) (node (node (lf 711652314142883974) (lf 131956025982983) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101167217918116) (lf 1080983769551077430) (lf 101167217918116) (lf 101167217918116)) (node (lf 141302345490641) (lf 828750302298767380) (lf 141302345490641) (lf 141302345490641)) (lf 3457325)) (node (node (lf 10671579287) (lf 810731501582188568) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1026943873765376072) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 909817290588504100) (lf 16711999689) (lf 16711999689)) (lf 3359083)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 15100813465) (lf 8486367048604578218008) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 1117002667207360584) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245347) (lf 7453367404769078444074) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1138699) (lf 819754097288069172) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 8633977040986658373676) (lf 12416589989) (lf 12416589989)) (node (lf 120410416439491) (lf 1117019159881777254) (lf 120410416439491) (lf 120410416439491)) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 109960223178824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 1026943872423198772) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 5682263784414951669772) (lf 1728659) (lf 1728659)) (lf 3211535)) (node (node (lf 101715631349911) (lf 136354475335800) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 900825484362317888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 891813891356016662) (lf 15772475619) (lf 15772475619)) (lf 3375425))) (node (node (node (lf 1597579) (lf 98965106622475) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 1080947480969527320) (lf 11476983971) (lf 11476983971)) (node (lf 13490495621) (lf 125352782102614) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 108863999901766) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 1035926879402246196) (lf 139275) (lf 139275)) (node (lf 129204361732267) (lf 1035951071141085228) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436383245) (lf 7231799291609604079624) (lf 5436383245) (lf 5436383245)) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 109960223506504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1053941277307781172) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 7453160222693544607756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408153)) (node (node (lf 14698143899) (lf 1080990363466727526) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 123159933616192) (lf 16711688377) (lf 16711688377)) (node (lf 56631493189671) (lf 8781587010278994346006) (lf 56631493189671) (lf 56631493189671)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 900803497686532120) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 9150611964845915668504) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 1053967671760863332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090855) (lf 999907975236354118) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 123157517230134) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 7379562419573154644020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 7674593206973476683784) (lf 14027448519) (lf 14027448519)) (lf 1720444884563509310)) (node (node (lf 47830433718291) (lf 8456421387) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 9150485880549023481910) (lf 12148170915) (lf 12148170915)) (node (lf 69825364418639) (lf 7453340366678639755276) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 4228128799) (lf 136347898544139) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 1035937872303800392) (lf 69823350956063) (lf 69823350956063)) (node (lf 127008828350631) (lf 936849888300892192) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 1237127) (lf 900814488306286599) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 8855247897879028072492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101460469257547055112) (lf 1053968771675144294) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16175194349)) (node (node (lf 2214731785) (lf 119859653435456) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 9150485879449511854132) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 7305766411889671651336) (lf 132506252353743) (lf 132506252353743)) (lf 3326211)) (node (node (lf 1253401) (lf 136354072559623) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 1035951071812173878) (lf 34638307680295) (lf 34638307680295)) (node (lf 140752589668560) (lf 7453250299084138692628) (lf 140752589668560) (lf 140752589668560)) (lf 3244337)) (node (node (lf 14966579351) (lf 8486313005409049673752) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 1117015866312949832) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1974501) (lf 8191147093527231856678) (lf 1974501) (lf 1974501)) (lf 3539307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 864774699795087384) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 128657491050582) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690250) (lf 882802289893998640) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 614411) (lf 900818886352863243) (lf 614411) (lf 614411)) (node (lf 1351817) (lf 119858310856748) (lf 1351817) (lf 1351817)) (node (lf 981897982089117834) (lf 7231754255613330292744) (lf 981897982089117834) (lf 981897982089117834)) (lf 135255098540210)) (node (node (lf 5570207763) (lf 119860189790219) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 1117015864970772532) (lf 62125695688749) (lf 62125695688749)) (node (lf 1720516) (lf 6272559594774731063308) (lf 1720516) (lf 1720516)) (lf 3326223)) (node (node (lf 101715094446217) (lf 15033524350) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 8486403099391829803072) (lf 12416639157) (lf 12416639157)) (node (lf 15772442787) (lf 1071957876451164182) (lf 15772442787) (lf 15772442787)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 9060401163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 1026940572009267224) (lf 55528894275619) (lf 55528894275619)) (node (lf 47833655337027) (lf 126452293746774) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856929839) (lf 122058139484248) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253963) (lf 1080962874132037643) (lf 253963) (lf 253963)) (node (lf 15771984035) (lf 1026915281496997932) (lf 15771984035) (lf 15771984035)) (node (lf 1695823) (lf 8191029983444245594120) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 1243006692703223812) (lf 15033491542) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106114751766673) (lf 864791189785149494) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106505241) (lf 8781343810401557757964) (lf 48934106505241) (lf 48934106505241)) (lf 3244315)) (node (node (lf 14698111123) (lf 1117019160754192486) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 1080983770222166080) (lf 12819259563) (lf 12819259563)) (node (lf 13208400242012121219110) (lf 7453250302382673575962) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 119856969080856) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 9150620972045170425880) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 1053968771272491110) (lf 1646665) (lf 1646665)) (lf 131407411994799)) (node (node (lf 1302663) (lf 1026920777309929483) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 8412580087702768582708) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 7231916385199915925512) (lf 14966972619) (lf 14966972619)) (lf 17249018049)) (node (node (lf 47832446984211) (lf 15034171403) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 1026920777310191670) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 7674755338759085572108) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 6375596059) (lf 981879286967664664) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070564040734) (lf 109959619199048) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135805189808295) (lf 891800693055733792) (lf 135805189808295) (lf 135805189808295)) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 119858310512651) (lf 40133852209157) (lf 40133852209157)) (node (lf 15503515811) (lf 981884785868062764) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1080992568462671978) (lf 13490512069) (lf 13490512069)) (lf 16175177937)) (node (node (lf 5436088337) (lf 123158187737099) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1026919677798563892) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670280) (lf 7674728314962298044424) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3547567)) (node (node (lf 18143619768329) (lf 14630764551) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589553824) (lf 891794095985967124) (lf 140752589553824) (lf 140752589553824)) (lf 3391797)) (node (node (lf 35736342700049) (lf 810731504266543128) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115288670369) (lf 8855464086054305038408) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081609) (lf 909828290939273254) (lf 16712081609) (lf 16712081609)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 8486403077401597247512) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 125359358771286) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 936845485422542896) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 119858848161844) (lf 1663115) (lf 1663115)) (node (lf 1515657) (lf 94566456410156) (lf 1515657) (lf 1515657)) (node (lf 8634058124478159274122) (lf 5903624711100845686792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479)) (node (node (lf 10134659219) (lf 1035937874518523976) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 8855464075059188760628) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106587207) (lf 7231790286609372577804) (lf 48934106587207) (lf 48934106587207)) (lf 3277077)) (node (node (lf 828746454143238280) (lf 1080989263955099748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 900825487046672448) (lf 12416639129) (lf 12416639129)) (node (lf 1603336999258325028) (lf 8781532967083465801750) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 9060728843) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 119856969007128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 131949851967574) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574767) (lf 936853182003937342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 98964502642699) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 7379517383576880857140) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7305631303900850290696) (lf 7449747535) (lf 7449747535)) (lf 25233924184)) (node (node (lf 10268876933) (lf 126450683002891) (lf 10268876933) (lf 10268876933)) (node (lf 132504104607889) (lf 8855301946572114755638) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066955) (lf 738667310608580620) (lf 122610245066955) (lf 122610245066955)) (lf 3211553)) (node (node (lf 10805747853) (lf 1117021359509012586) (lf 10805747853) (lf 10805747853)) (node (lf 12752076954) (lf 8634103152771341254720) (lf 12752076954) (lf 12752076954)) (node (lf 15504007367) (lf 7305658338692754096160) (lf 15504007367) (lf 15504007367)) (lf 3178841))) (node (node (node (lf 13221798021) (lf 1035911484024225803) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 9150666008041444212760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1080992568060018794) (lf 48933703852103) (lf 48933703852103)) (lf 1080995317913600174)) (node (node (lf 1695903) (lf 1080963975456096310) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 864790092957876276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 855785093397463048) (lf 16040845519) (lf 16040845519)) (lf 1157561459784024256)) (node (node (lf 84023517546408279781031942) (lf 125358956437604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 123159933534262) (lf 169328347856932) (lf 169328347856932)) (node (lf 123160269373598) (lf 936825694213242892) (lf 123160269373598) (lf 123160269373598)) (lf 3309867)) (node (node (lf 10805829787) (lf 9150359763266782461976) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 1053962172994764872) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023753) (lf 936849888569327652) (lf 15504023753) (lf 15504023753)) (lf 3359079))) (node (node (node (lf 9740205143286557491204) (lf 1026915279751708683) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 8855256905078282829868) (lf 12416508069) (lf 12416508069)) (node (lf 13490512009) (lf 8634112179761805312100) (lf 13490512009) (lf 13490512009)) (lf 141303419117745)) (node (node (lf 11879456909) (lf 1053947873035026443) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 98964502921268) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906933904) (lf 891787498916200456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3227913)) (node (node (lf 48930482233365) (lf 126458870685798) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 8634112154473037873206) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806339) (lf 720658409657204758) (lf 6778806339) (lf 6778806339)) (lf 3359031)) (node (node (lf 1297071879269629968) (lf 8412535036313332006936) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1153027620231119008) (lf 8855473093253559795784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664420122824) (lf 1071957877524906022) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3457393))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 981890282084106264) (lf 123708011454623) (lf 123708011454623)) (node (lf 5570601027) (lf 1053952272424058952) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098538) (lf 936839987864404006) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13490069641) (lf 1116987273641295883) (lf 13490069641) (lf 13490069641)) (node (lf 12416508041) (lf 1008916279237083180) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 9150639029324633423974) (lf 936859236700815496) (lf 936859236700815496)) (lf 1666396739890462770)) (node (node (lf 11879587985) (lf 105562176995392) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1080983769416859700) (lf 12819226795) (lf 12819226795)) (node (lf 1522263958621798418) (lf 999873890375893000) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 3195149)) (node (node (lf 88520954929301) (lf 131956428824688) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 9150639002936354357302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772459235) (lf 8191102048734865047574) (lf 15772459235) (lf 15772459235)) (lf 3277119))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 119856968679448) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 1035953265466703958) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 936856486981271620) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611021453) (lf 1026919680147488820) (lf 11611021453) (lf 11611021453)) (node (lf 10994736874783114616842) (lf 1080983768879988780) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5033730061) (lf 5903633718300100444168) (lf 5033730061) (lf 5033730061)) (lf 7986798679)) (node (node (lf 14161207443) (lf 1080973871060746312) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1035926878798266420) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 8191020978444014092300) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 1270031589404983306) (lf 125352782102539) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416622745) (lf 1053947873035206720) (lf 12416622745) (lf 12416622745)) (node (lf 130307497435301) (lf 8781559988681230073878) (lf 130307497435301) (lf 130307497435301)) (lf 3490121))) (node (node (node (lf 4630683653) (lf 900803493189844999) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 8486529178191163850776) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 136354476015736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324271) (lf 999906875724726340) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187975) (lf 900819990360948790) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 8633895980591412068404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 828753600028393480) (lf 7449731143) (lf 7449731143)) (lf 69826438225983)) (node (node (lf 1220741) (lf 136348502523990) (lf 1220741) (lf 1220741)) (node (lf 3557187603) (lf 8486403093894271664182) (lf 3557187603) (lf 3557187603)) (node (lf 122060489179290) (lf 909828289194442764) (lf 122060489179290) (lf 122060489179290)) (lf 3309861)) (node (node (lf 1302559) (lf 1117024657037197323) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 119860189904968) (lf 35738356211743) (lf 35738356211743)) (node (lf 15503777959) (lf 7305703374689027883040) (lf 15503777959) (lf 15503777959)) (lf 3211615))) (node (node (node (lf 319495) (lf 810742494416699403) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 1008905284120641580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 136354072608888) (lf 48933166948361) (lf 48933166948361)) (lf 202317723713616)) (node (node (lf 2214731789) (lf 900825487919087680) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 8486403092794760036404) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 101164197281800) (lf 7583965201) (lf 7583965201)) (lf 3260675)) (node (node (lf 819738705199775878) (lf 131956026171504) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101167217918100) (lf 1117012566570106934) (lf 101167217918100) (lf 101167217918100)) (node (lf 123710025113761) (lf 7305631310497920057364) (lf 123710025113761) (lf 123710025113761)) (lf 3522861)) (node (node (lf 12819095707) (lf 981883685014241304) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1035951073020133448) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040039) (lf 936838888352776228) (lf 2040039) (lf 2040039)) (lf 3391851)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 8633941001194523066392) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 15034171478) (lf 13624713411) (lf 13624713411)) (node (lf 130307900137643) (lf 909820589123387434) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 106507) (lf 819754091852234763) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 8855337969871575646252) (lf 1450149) (lf 1450149)) (node (lf 129206509461699) (lf 9150666053121420951658) (lf 129206509461699) (lf 129206509461699)) (lf 1859795)) (node (node (lf 1204243) (lf 109956934729739) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1035951071677956148) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 5903624713299868942348) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 101715094462601) (lf 136354475212811) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 981894682815037504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 936849887629803542) (lf 15504007363) (lf 15504007363)) (lf 3408193))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1116976278525362200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1053968763756265558) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 999907981276201030) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 1035926877187244043) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 1053965469650599980) (lf 11611234467) (lf 11611234467)) (node (lf 663565) (lf 7305586267904576503816) (lf 663565) (lf 663565)) (lf 16712130743)) (node (node (lf 1220629) (lf 14630436871) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 9150666023434607001652) (lf 12953460909) (lf 12953460909)) (node (lf 103367511405016791359471638) (lf 675616915825278988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490073)) (node (node (lf 1269907) (lf 1080990361923141643) (lf 1269907) (lf 1269907)) (node (lf 136902151184537) (lf 1026940574693621824) (lf 136902151184537) (lf 136902151184537)) (node (lf 61029808136231) (lf 999881586957287446) (lf 61029808136231) (lf 61029808136231)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 83571944112152) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 1026904286380720152) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 1080989269525135460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192090831) (lf 1071965570348023878) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302667) (lf 123157516566539) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 864790090273521716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 747672310840082440) (lf 14966989007) (lf 14966989007)) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 9329164374) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 900819989488533558) (lf 12148170899) (lf 12148170899)) (node (lf 69825364418591) (lf 7453376395475658784780) (lf 69825364418591) (lf 69825364418591)) (lf 3260711)) (node (node (lf 6375612447) (lf 6641602569237720039448) (lf 6375612447) (lf 6375612447)) (node (lf 69823216672815) (lf 1053952271081717832) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805726941383) (lf 101165807894560) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 1368199) (lf 900814492534374444) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 7084369473998944649260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095304) (lf 1080990369439416422) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 17248952559)) (node (node (lf 3288473609) (lf 119859652853771) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 900818889976905780) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353737) (lf 7674701293364533772296) (lf 132506252353737) (lf 132506252353737)) (lf 3449251)) (node (node (lf 18143619768341) (lf 136354072682616) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 1053965470321688630) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709957996704) (lf 936849887495585812) (lf 123709957996704) (lf 123709957996704)) (lf 3260721)) (node (node (lf 14966841503) (lf 8633886957998994522136) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 123158725115976) (lf 175926222913568) (lf 175926222913568)) (node (lf 16711983305) (lf 855785095410728998) (lf 16711983305) (lf 16711983305)) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 981894680130682904) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161600707) (lf 131956025983062) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690218) (lf 7674737344151785357360) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155211) (lf 98961818288139) (lf 1155211) (lf 1155211)) (node (lf 12416589961) (lf 1026915279752052780) (lf 12416589961) (lf 12416589961)) (node (lf 1053955576127045770) (lf 7305541231908302716936) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023543)) (node (node (lf 1812127763) (lf 123158725189704) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 123157382938676) (lf 62126769446959) (lf 62126769446959)) (node (lf 1720468) (lf 6493920523659648335884) (lf 1720468) (lf 1720468)) (lf 3178773)) (node (node (lf 6789122479188201341064) (lf 1035953267681312868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 8633977051981774651456) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 7305766419586253045782) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 872488965) (lf 15033491467) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 1053962169773539352) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 1080992560946430038) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826572574823) (lf 130854232637528) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385035) (lf 1080962875944468532) (lf 385035) (lf 385035)) (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 7305604282303086018568) (lf 5436465227) (lf 5436465227)) (lf 206716307161176)) (node (node (lf 10268876947) (lf 125353386082390) (lf 10268876947) (lf 10268876947)) (node (lf 132503030833297) (lf 981890284097372214) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882073) (lf 828750301761896460) (lf 66526426882073) (lf 66526426882073)) (lf 3277083)) (node (node (lf 10805797013) (lf 126452897923174) (lf 10805797013) (lf 10805797013)) (node (lf 12819194011) (lf 1117012567241195584) (lf 12819194011) (lf 12819194011)) (node (lf 13208400238163494748198) (lf 909828290133966874) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277139))) (node (node (node (lf 13221601413) (lf 123155503964184) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 1035911485635477528) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 1080990369036763238) (lf 44535120453701) (lf 44535120453701)) (lf 1080995317913796814)) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 8486367063997741006900) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 7305703361494888349704) (lf 16040714443) (lf 16040714443)) (lf 17248952545)) (node (node (lf 84022336846697872777953286) (lf 15034171531) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466531) (lf 1035927976699150390) (lf 1466531) (lf 1466531)) (node (lf 123710025195679) (lf 909804096448970764) (lf 123710025195679) (lf 123710025195679)) (lf 3195179)) (node (node (lf 4228112407) (lf 1008900884731887640) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 123159933681736) (lf 12953575607) (lf 12953575607)) (node (lf 9076870067985174806694) (lf 936836689329520672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 123156846141484) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 1008906383632285740) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 1117021365481701482) (lf 110514274869385) (lf 110514274869385)) (lf 132507057660081)) (node (node (lf 5436219409) (lf 1026926277217255488) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1035926877187522612) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 882780299661443080) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3383707)) (node (node (lf 48930482233367) (lf 14630871166) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 8634103147273783115830) (lf 101717107957911) (lf 101717107957911)) (node (lf 1859683) (lf 936830092259754004) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 10625612834976808763408) (lf 7379517368183718068248) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197630113) (lf 9150611991234194735176) (lf 141300197630113) (lf 141300197630113)) (node (lf 2040049) (lf 936849888703545382) (lf 2040049) (lf 2040049)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 8633977029991542095896) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 126458870415446) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 999895880608448560) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 123157382332423) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 123159933452332) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436432453) (lf 828743704423596040) (lf 5436432453) (lf 5436432453)) (lf 8121147447)) (node (node (lf 12013707411) (lf 1035937872303685643) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1026919679543509044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 7305577262904345001996) (lf 52232775721031) (lf 52232775721031)) (lf 3293461)) (node (node (lf 828750302635278472) (lf 1080989262411497483) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 119859653034048) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 7674737329858134196246) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 810731499300257799) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608644) (lf 1026943870544150552) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630687948871) (lf 125359359737956) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 999903577189843006) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 864791188308672523) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 819754093999734836) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7674566185375712411656) (lf 5302214727) (lf 5302214727)) (lf 17249018041)) (node (node (lf 1253525) (lf 126453166162006) (lf 1253525) (lf 1253525)) (node (lf 8855301943827497320592) (lf 900819986804178998) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 10738679956) (lf 1117021358502264843) (lf 10738679956) (lf 10738679956)) (node (lf 11946770586) (lf 8634112159970596012096) (lf 11946770586) (lf 11946770586)) (node (lf 16577847527) (lf 7674593220167616217120) (lf 16577847527) (lf 16577847527)) (lf 3227993))) (node (node (node (lf 7231862348606289805445) (lf 1080947482513244184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1116976278928293912) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1117021365079048298) (lf 44535120453641) (lf 44535120453641)) (lf 1080995317645164718)) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 900818887292551220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 882806691161735176) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 100615582834835) (lf 126458467762187) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856916) (lf 1026940574022533174) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008928926708908190) (lf 5903633724897170210836) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375405)) (node (node (lf 10805829783) (lf 6715425574329711493144) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 1080983770759037000) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 101166076330020) (lf 1892581) (lf 1892581)) (lf 3408231))) (node (node (node (lf 9740205143287027277830) (lf 1035922481355735084) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368229) (lf 7379562415175108132908) (lf 1368229) (lf 1368229)) (node (lf 14027399365) (lf 9150621013826612281444) (lf 14027399365) (lf 14027399365)) (lf 974947)) (node (node (lf 14026940557) (lf 1080969472745799744) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 123159933517876) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898621072) (lf 8191246156226359771144) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3260681)) (node (node (lf 48929945329673) (lf 126458870415371) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 8855473083357955145782) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 7305649325995941199894) (lf 7181492323) (lf 7181492323)) (lf 3408183)) (node (node (lf 10625612834976808763408) (lf 8633895965198249279512) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1153027620231053472) (lf 9150620998433449492552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925227) (lf 882796792335859750) (lf 1925227) (lf 1925227)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1e40186868a0f1ee428346ed8f6e141a00ac6ed00291ba637480148dcf1b9c00a46e58dca0052371c6e300291b7e36f80149d87019c7614ee1822e019477041a5839206927aac4cd1ea93a5604d8e949cdf01c47374495813a125224bc09d092d126e04e849a84f701bc13d42b781360ada226c0710899058e036816282d301b40b4416b80da05aa045c06b0115059e036816682cb01b40b2444f80e2113a228c07108a13a0e20a8e829caf01bc72b4f83861e3c827c0c18103f13dfe03681df031a058a0d2c091022606927bec59300693dee01c8f1381de3c4c37d871990361c6409a4f7985923dde3bc87658ffe1d927bac0ef1e253dce03681df0316058a7b8c11d024e145a77bc2ed01e60f9c18f43c1824a0f023abcef70ead3ce679c83d488a701c422947898f9a1e227b7c63718a91eae3c587aa8e6320643984f6d811e03a4160804101453dae088816f02ad3da60ef80e09ce70144739471186121982134c06704d1030e38880c29ecf012c07c8ee89ecb042c26680e09ec7042c26780e09ec30cac070471d8fe21c727afc3e703ed3d763cc86f89eb720043cb879507dd3d66399879a9eaf0e741c44f5580de11e42e384509e63198c27c4ef19e6207fa777ceef01853b0e1788ec28f53206c3d4470b80c6030c38588190df201ec0028f3e866f0cdc070479d81863bc40ac470f81861c2c387881910121be43ce8f5508813d3e0e980911e9d3d56003807a8933027426a84989ea7133c2b14f5186de1d427a7c11706de3c627a5c4b700c610247a54f4d80c63d2e22f84428e931d240514ecb9d96030a38ac71501853d2636383d49e8f030c38588190df201ea7a2c06302ea05627a1c6fd0f653d0638580c29e7f3b141344f399e72030a402c81d100a1a1a79ec0ef1d813bee0318efa9e7703b403fc06300fd3bee01d80769daf05d407682eb0ea3018c77d87cd0ea2099c00780051dad3bee03187010e523bea777ceef04d93ce638887878fe21e1a79bc7250e693b6e00a80c31db61b8a3aec7cd0eb91e8e3c587a28e931d24061470d8e1a030a76ec0c31dba069273fc0c309d239fc3854f359e5a0fba799c06301ca028c03c86fd0e110a8e04982a29e631c9439f4f2f842e15d2796c80f0f213cae34c86b89e5311e427c480f9022203a389c71301853c9e09785169e4b3ad41ae4f2384260ffa40fc821103e3aea790c4d101c13c7e26e855e8eab20643aa474d90121d3278ec73f0dfb202437e4f1380ce3c4a78dc17503ed3c6603280c31de2057278bceb50d713c563ab8ef70641064602681909e2700e403b4eb79d6e1ae2383c81b0e0d1da63b483208157025c0554f119cc61f4a766c6871d9a1f4a787c41f0a293c363a58f0b90361d5a777ceef0e993c2610984009e0f025c02a80ab81fe02aa77fc0671dfd3bae04e84988e931c2c40c87048dd7027426584988dc31d243a886e10dd61be43d08eea9e0b1c3c0614eeb9dd601ea781c8090f393c063a887cd0f413bfe11182689dfb102429484489df701dc00181569df3028c18f87071def206c3b54ef5813a132c0704ef39de2030a776ceed01851c9640487249de31c94777c8090e1d3bb63888e8d02ad1dc637587709dd7001c2214ee9812e02aa390c8190e413b9e032803b01da05d4772c0771d7f030c75f86f88e6f1fc439b4ee388e610c2769ced30e913b860e881569dbf20643a4473390361cca3ccc8190f313b763998edb90361c3276cc73b03f13b2e76587128e4f1c9c3f8874e9daf055c03b8ed58e423b4e40c86f89da31cf4767c81b0e313b3641088029d97099c764c6eb0ea13b1e41187e7903a1f9a762c75101861bac3894ec38446099a760c31f0ed3030c3b48ebf90321c2a3fec8270cd21bc637887fc9d7b1a6437b86ca9ccf13642b147838d32399a37ac6f50f051bde37b881e9d771a643664eb98d763ade1af8eb5901a1dd640e87748ddf203c377879107d11bde37b880b0d753ace18883e88a571a9c21d852a9d630d241b34eaf825e0d7a756c6af0daa0e6c3604eab8d321aea114c22900693aa635286cc8efb20843be4ea7827e145a3bbc77707d61bbc3c84ea5903e20843b94ea3874e050a750c34306bd050e1a5814306cd3a7e0a98372900f1b541d686c08e5f201c34346f38de61cba74ec2130ae93a6e377878106e51eee41087ba9d330eec1de8357056d0cf64088776865b0cf419680e09d2f0c740fa83ee9d2b0c1415b44ff8d92199c40f88210fed13d627a80cd09fd3a4e35283c906e13a461dd83bf1d1f026c1138307056d39ee20a8e7a893b027426984150939112e038844a832301ac080819101153a363f887269d171134744c5bd0b8a1a52743c34b06c93a1606980d9006908a6114822b0d293a0e03884d308953a0626e80e08f8b20643e24e7f90321ec273ec3030cbd39ee04e84d3092915ae2b586c49cf315943624e778db61b12738c09d081e39c22aec4cd00e211cc206844c8ab3157406e85589ceb078c2b384cf0abd39ce03581050902022a738c4cb092939be266847b089539b612d824b006939ae35c859b1cd320343eac81d0fa9399e35c86cb1ccb202c731c821103d398634e85370d75397e36983a10d81397634f86ba9cb7142c28680349cb30c6c3354e57845a0c1413d4ba1974214cc5c842c586360b1272ac43b08d5) (ReplayFast.packedGroup 6 0x41e626684f8a0ef18dc604481f903e202a83ac5a120e739a435c50718af6167a837d05b01c202641df506d9fda181a835c66920d31bc440950679ffe39727e9cfd30881419669281791a15418e08480fb1a45418615d82a29e2b180c78a505f88d211946cd505d83a23eca023c0470269416e04d830701c1416608881171a191e76032879c9f1707447c5505780ba00d282ac58f20a71ac434a5051819a032c32e475785d20c7c3ab82a2a09f0ba410f82bb054941360f2812302d5412e26c84509de7072c779815aa093181c823c3c305420ee2822c33d0f2141061eb903786a20ee26dccdb9080140be26e8e7c9fcf398c3644db99f5615d24dcc5790b3526ce2da89af8f161f4a4d5c32f080126661d4836692ff09341b2495f8daa1b12440c6310d9521764af885d1366220482086c4923f0c1c1f14881a05e26644d789b90122025404988810c4626ac318897f0a12247c28a81b3084e36e42a28d3b8aaa125a457c5090a2922064409027025e14240a48515115e107c69d4999a04e21744d9808f01261b4436286270c4a3f9c44089990fda1d9c81b82c89b7336d46dc83090cb1410e30f86c4875f1b541d786c0a0831b4c4bf503f8c521b12817c99910ba17c44d9491f923e40bc28a503d8d16145281dc5990fa21fa281cc109043140a636886c49a77023c049823705921d8c19e87d106c21a0c2cf491f883e40a448f885d1366144c4bf895f0da6052481c85f1110222bc02d8095011e266421882370066103c12e8549037634ea81cc095011e1b1431486270c4626644d789ab09ca40567f79015096540de11b8149115d40d63bd835ca06707c42b8503186960efa817c50912bd40b62848518a057023c0498ff890bb2174814c95f204f142428b50258366070a811c42b0a35408636d856ca03f1b5c362500b8dae13bc2ba493d86860f241b9485d92be142409789b90d3204fc42e81b30a8a152c49e8e61101a202c3ba8e632016405c366501d85660efa304c6310c11406e2c38614a033084c1fe500b86820d2c805501787860eea80ac7cf0f59404e0d98544a0231b6419d8400a01f203435d500d8db21b12805c35f115d402620f8598a00f051c28c50058b16162401a50038a12150a19bc09501261822194c329066d400635d8fff9e5a0faa7fec211040a03827fdc14906d13fe618d82c69fef1d9c1644ff587860faa7f9c2b30c2d3fc615983b89fdf02540498fe49fdb203c3f44feb865e0fea7f4c4cf09e603827f3c0950126189430f899913563f962bd860a9fc7019c3d08f031d923c1400582689fc3025c07d80e09fbf110c7ae807a9fbb13640ee853f0422156a7edc2ed07ce0f4a7ecc58d0c293f5e389878907a53f5601e845b08863f4e7ae80789c2b116c2308e149ee7048c7b9473d81461cf40fc4fd1873a05aa7e7c1d706de055a7e6c1a102c53f2e2068f989f3718847cd4f158576087c78a4f7d80ae3ba2765c09100ce0bdc0e98eca8b9f16547be45c98b92173c34a4fc9865e3ba220cc419082e1a527e3c09305e63b727e2ced304d13f0e1fb86c485b30b647744fc1843a3bec76982669f7f0d241b24fbd89b2114a7ddc4bb0f2d3ee60298ee89f6f159c10c4f6585e23d927b4cfaf07c519f60368f688cef19f433b86c49f6b039401b80769f67045c0d3405581fa015416b8ee89f630dac1f14faf86a20efa7d6c3db01c13eae18081ef1ec53ea60f78e809f4f197c32e8fa58b1a186a7d1c4050881193e32780e09f4304740b54f8383d601b47c1473d8e0e1cf27cfc4dd1e993e761c283810d293a061878e809f37161c30d4f9989b2112a7cbc4cd08953e561ae87750f1e0fa27c9c67901f613e233cc6790cea1b127c8c5490ac53e3e01984309f1b39cc28d4ed98f2e3b627c5c1591e6f3cdc0d34f89826a3e1e38e86e69f0b10342294f6584463d927b5c5ab08a53d963aa82a89e9f1a1c3b94f4d861e197a78ac2e91e2a0a927a2c0fb1dd13d0637e80769e7f03fc27c4f338c460b82780c79507d5104e20984110d293bf60ea87969df30c3c1f14eef8efa1dca773c2eb104303a402082c110410e3e0ba8ee0870f0e1c346838e9daf3c042214e8b8f0e0f4a410c08f1df120760338f3e9037019c777481980e23a2a370c0690dc120460e58ee6901312ec274480385ee3d3a3ffc4c11df91fd60478f328fe7072c7b547f180e23d923f5c1cb1e891f960e58ed68fc312e47a6407b80c601ea03bc06300ed01f6031807c80f3018c03c426780ce099a152c0930549069e04881a6888b01a4222444380d2110a051c08f014511060348440889301a4224444780d2111a135c06704d509be033826e84db019c136415d80ca05720acc06502b1056e032815a82af01940ab42a981260aa2245c09509150a9e04982a68e5f204439747d790221f823c0c8110f011f4640887d68f5f20743d74761903a1d82372c8090dc91efe40487be8e37202438d479790323d0236fc8190dbd1e563cb87948ef71e5c3bd47678f2e1d9a3d3c7d10f4d1f8e3ff87ea8fbb1ffc3f147a58ffe1e923ecc7ff0fb11a1e41086868f9f20843f2478b90421f72283c78b0a0d1f363c587f48f971e2c3e747c38f161f0a3dac78b0f691f063e687f28e8f1f343a346ed8fe21bb23dcc7f10f951ede3f887c08e831fc43a046e390361b8a3a2c81b0e89)) (q (ReplayFast.packedGroup 6 0x339c64accb9033e328a021c5b11a0a3264063845501b213e42b2807100d6010c6499153192e116464a40439932031c22a80d909f201c4037806b004e005c0218ccb08b2456466440439932031c22a80d909f245cc0214c93818e4592021c56700e201ac33d86711926010c67985af19f1010e038806b08b2010c66b4c938ace01c4035867b0ce2324c66a845919ad324e04f808f00e201b4035806105d6324c0218cf3195a32ec67c852302ee072c263879d0b5a0044224404380d6027c649807100da11640218caf197a05dc0e5873d05820a4c6614c99818e115406c84f90cc6159c2b2807100de01b40358061004e33f46598ccf1982072c8a98c99011e039c8b98cf70cf619c466d912b1a120bac26387150f9a19242ff8497094e34028b9c0c708aa459606c84f9004e005c8ac5153802e02ac8a6c6270d8944c634f8f171d413416035807119fe341c22e91751a093f9e0d9910c9b5719d427c45b1a262115406c80d51fce117c23085b112fa15842f18daa8b63115406c80c700de16c48b24fe781b203540359173229916c6894898d0b6216bc35b880b1fce2642898d13101b2035403891731c9a454c28a5131a25244c44c64ee781aa031c0388193043206f41f28ee71aa545ce8949173131945de40687751d4144c622a8027002e45dc2184e0180e201bc70191311c0137866f184691bc145de2f685df130e25f4272869b0d72204c37886670c6e26426b9cd7308d235d28bac45522dd45ce29989349aef118422f8d76a2e3409c2b1516f81b2031c33c84f8a2db150487e516b8d0e202a651c1770a46213a3d3cca508ba328a2d6c79f1e063a34782800902b1052e3d3881482330bac030870d0e2644443718ec90b6216b408c811b04ce1a1c0a5880b0d6e21828b4c2f71ea1459e14c8e1c9ca709a41b58e529abb01bc70382eb00da36a406a80c702da05d46eb8219037a0f944108d5ca2cb13dc7035163a01a08628b0c77506c5457e6c881751b9d45767158e2788b6389a8adc455224145662f68430a2af05d46b14d6780e201b46bd81711acd455634c86c89de70dbc17b8ef2a2a714242ad5151843a44428a7c027002e1894218514d8ac2341a8a5c3e319e1452606c80272279422e0e8908aa28f221445c8237134145163ba835ca28715e42cc5141846e168289fc5a3086144f630f8496a27744e46704fdf802600147ef414b829e052c76d513988be1194712513780e201ac683845f1c9944d677d86f904ca1e5a899c63712593e561a18f949fab10147ea513180e201bc035845d08d2332a897d0a70b3144b681a89b8a25701c40358d090b5e33f2729c0d500e201b46d48e4906de16bc71e8ef91ca544a689391289b8301bc036806b199e36140ba8dc0a25344a41d6806f225e38240368daf126a44ac89480d701aa031c89682191bb205d41cf884306de0f8c71f512f926a44bc895806d00e2368c23085fb122d44be89483ad126a148c8958179225244b41cf807101aa01bc70280d710860dbc1f18e3aa25b0ec4894512b80e201b40358d07196a148c67f512980d6449c67491272251392e35084fe9b5701b403880d9018e13f47288dab1c961184291890c89ff18dc27f512980da01c471a8e2f1b26118429185fb1219449e06c80d50ac1449667381771955448e0b78caa9acb35940ba817b1ac135966b281711af10576137872702b9448606380d90cf213f288fc06f00da1abc1a8838ca23b0f24754911b87d244663ca8828a22f06cc0df51158eea0d7a889c6ff0f3e117c220800700f13f6e0e68fdaa2230bac40e46e18dc209a2887c68f0d2608ba886c3510775442e20284590881442610e910785f209a2882c04b01f2022a881c01f004e00b401991019cb61462226ce85089943fe26d844ca1fb103c24a50fb85de03a47824f4983b60bec7a450f983a2045c0ae50f780ca076438950f5883a1a52879c0c7018a103c02d8034830f061c0b250f18a8239ea877c2f104dd43b60eb815ca1d73ffc35e50e9872e0ff2873c16507214396036806b042e0662871c06d02ca00a407050e1901a1f542cc50df8d361ada86ec51721b7146c2858430a1b31abc1cf86c0a1af15ec2cc50d5884a166275ad0d50fb2166c33f86830d723ad41b050d58ef2204c1b090d38d021ae2868c6c31e45433e0f0905aa19b181476386c8a07707047dccfb9037d0d3e2bd903b0c0904ee1a7813b06d1432e317857f0c0943261e483ea9f4b027404d8fa4a18f0fec862c3110cd1430e6638df108b637ca860cde91bea180c6fe50bf8fa21fea85ec57b0b3640d681a87daa1771dd41b04fc59f8a01ea85cc4e50ccd42de04e80990a8d42d634586c0a167085c20050b19cc61b2a857c6250d89425e04b8099212d42b630d861d0c3e197a855c62d0d9542a62808f0ea14f1f643bc50a5812e02640e150a1812e026485050a38af6166a850c21303813a7e3558e9ea13f027404c909d8a1215222ddc5bb0d29426e3788666a1331a7c84c4e9b9d36209284cc3730d761bd440b50978416070284ac097013208340e05093812e02640e0509181260ba4389508f821613ea846c5af088d422e08b879ca11302542608796a10f0bdc0ed8f04992703a40798c92a10b014c167c0fd059e3ba2841c6a10d95420608381e101c141fe083907d83c6038283dc4db08a1) (ReplayFast.packedGroup 6 0x874013801705823332668c0ef007201c422a806d1b4211a40bf8d9f00ee1c043b88cbd1a5601b4038806f1b060bac06c80c7004e005c27c84310cc6169419082c11afd32f606c8f92995f1e9c3848071197a32ba665c31b07dd32f622a80d9018e36ac65e4cc383aa069a65ec45501b2031c2b584f6995f32bc23484671c8132be72184651c911e9e03887a71b9232bc14c8dc6995f010c3d3870900e201b46bd8111025e359c0378f7b1b791e9e384807100da1e9c65781cb1b3e11a46d04cb79eea0bac75f47a7995e072c0368071039e368c021812f08aa456c73c87a7038932be384804302f603b401c8caf1e821cfa657c709008605ec07681f8992f1484427470980e201ac0218ce1197a33f4035807100da32bc0b9812f0e12325c6618cb703722042661c06b00e201b4657817302223e2a408c199109d1c26035807100da32bc08887091f1632da384c03f00d601c40368caf022201bc66581350e2e1c6c39087091f9e056467680af076e028c4088cd0997b010c035807100da32bc670812f08aa330c65e8cfb19fa05cc290853308c633fc6798d01025e005c36285a321b93406036806b0d7e15a40cc886099f3107c8164cd78d16145a65ec45501b2031c27c804300d601c40368caf1986335c65e816f025e335c035807100da115400b8cfd033214cc43085eb21b9335e035807100da32bc2b38cff0a4233f2662c68f0a31330e035807100da32bc67e8521192b14cc894898c90230af415f8cd7051a330a3d3c6c301b2031c8a984f88e9341a433345b186de1f92235c6f900ed10de40986bc83270874133414b8c6e16ca08cc6370792420a03ac14b08d5010e021854b00de01b40358c9522ea32643d380750326131408c8cdb1a0632cc66780f705d614a441a829321ee3314764821d04ce0dac1b78cf10b6233e42b641198326152c28f8118832701c4035854b00da33f46578521023324d42b6856f0d7e064c4a38539109d01d664c854b00e201b403a811908d2367c0bc8521109e064c2b78934823301c4700854b00da392470c8da101e212ec17581d90526378401d81191dce375441b8810823301c4030856f037a354c04782c10e9101d664c854b00de01b4262846108be381c6d48e1d0526076429480ef19ee379c41a816d00ea08746ae91110ada10dc35f811899f3035c06a86db07c533de262806103b214a441a8ca181de0bac3cb879d0df2000c03b47a780e21e9c6bb8d728f4f01c403587a719413256021845501b2031c038806d00d60a6464c8cf719c232ac67384590cee337c27e88390ad6325267bcc9908aa0364063807100da01ac33d84fd19ee38b46c684670a4205e4712884f107215ac0cf4cf799321154036806b08b611846c88e290a5220e42b5819f22be213a64cc071193233be677846119eb117c7194cef9c5a33262348e2a8b6301b40358cb30a5224d22b2c2991c51010e0218cc90aca16c266cc2231039333611e8597086132ee11b8363214e16822b2c56522ea118422d845f08aa009c00b8cbb1c8933262d880430aca11540388027002e45d4664846708d232ec7204cc980e2115401380171c92119465d8e42997f0bc477f49c9a2b213e241cc0d9018e453c27c4831938a0c6c481456580e220c441d88391392159414c8e1a939301c414c8e1708d2386241dc45f08c220ec2b291671c6520ee71a82991c3d20c636b845501b2031c037883108be118441d883d09f2394241ec6db01ae035403685690aca375c6d487e506d60dbc1f18e3c907738242b28e06906301c40378839106238142b28e00907338b471784690aca38aa418c83105d62724077807110720a4c6f1483982f211a441c81d71ea120e636986db01ae03540388cbf07c620e466a839d10c120e61ce886490630bac4e480ef0da61b6c06b80d500e220e44188cd902f211a47e0836b06de0f8c65f4831843a0bac07787e51062204441d883d1e56399475449c980e201b46d08da308d215946cf483985d603bc36986d70db602fc41c8ccd19922722666c6db01ae03540388ccd19b205e47a88fc11f6232fa66cce4d0ad23752666c07100da35ec2b48da299930bac07786db01ae0354038806d07ce32fc1f1836b0fca3f040c08da0997f38e42b28e3a939323fc48189071e561a6431d8e650d9120e636986d70db601c42349137097a138c2b489c911fe27146ea83e70f05010e2d8845500e201b40358d050086326441c8cfd1c0233ec657846319e60a4c661821d19921b6c36b86d30ad20a6465e8cd702ee03d467c8cbf07ce20c427188fe997f01ac03880d701aa33b41ce83e2907332640358d0508aa009c00b8cbf1a06115c25c8cf70526331465d806f00d6333c10e806d1966035c06a80610db61b5c36985690532330466d81cb01ea0bac4188cf107c60dac133874d1e0a20ec41e88390cca3af2418c2eb039601841b783e704ce20c47624cbf993201ac682845501ae0354037806d08ba11646668cb119ea148c66486db0da615a414c8cbf19b205dc67c8d091a0233bc4814d0981ae0354035890719df0f9c1ce83e319dd340607980610d323cac4058e630d921b3426383e710623bca67cc84510ca21841f38cd5903e3caa664c027002e32ee89f86c4993301c40358ce119ce117467240438b623414038806d00d6159c0218ce11956))) (q (q (ReplayFast.packedGroup 6 0x225440088b50ece025404784e50f5a224418d88670c52188c45488b3084a40523d6c8bd0ece0c4445190d10786226c3d688bb19aa33462a58ccd836620e23d6c8a30ece0c4486883c30d86084c200889b0a1220b444a8801116a139404a808f073614542b8888f083e152c2598ea91cc61eb265ed0b50a2920b64518801197a226c2848515085620b43154cbd913618a431188a911663fbc2bd87e90fa214247878598905b1d9c40088b50c46219c18d889111360c4441686c3011a1424813851500b6109c09c821321a200d42ba857103de165427884eb20763a0482d85410c39200630f88b30c4a22a47f787e90fa215ec2cc841f115e226a3b3c08f0126200445a86270c3e189443388b311523fbc3f68767058d200604a8093100222cc65e87e70ff21fb43b387e90fa22004459808f01260b1c4338629115215ec2cc84ab0cd532f630488bc9003023c049862310ce0b1c3b187670fa2200433584e5112a32f42f4885c997b18844548cb78af212ac2cc4cb582ea45a2658c66b20d21af2657c693071932b676a8078888b10142224ca382d23e840d04c9985763bda64ac4d70612184c32d46e19fbe1b82649c22321dd26ce353869d0d4632324a1c931180218bc60349318c6e18c45fd42cd877e0b34748483d88d213a241dc21d05ee099a41cc5090a8920d62c88034886b1a6421a482f881a3e5a415c5c121fd2046082848501151fce1068164845b08b474a47a78dae453232cc40f0a29195e32b80df0cb11c6615982de8e1315e44dc863713651bde3a2874a8d7f0144241808a8acb1a6c2bc90e10d71116e2bc8439a2d61ae2030c5af220d010e030870900861154036843908c2116c6cd845f192636a221cc06d00d604bc22a8cb308ba11646588cad107210e473c8cb50a3e409c4984439926a147c64a44358dee1b22130c2a30eba4242030c04304c21c24097806f0d7e118422f81710e320184703843521ca0a6470e80ef1eea0bac37c8edf0526379c7e0821d1ca510d638c87090d7e117c230806100de381c021817104c210d472884390aea459c0378e0702e204440778f7505d61be43908edf05263f3c6f38e3d1f8208741f98e5288731c2422f8461107a20ea030c0430d7e05c4097806d00d61e9c0cc884f00861afc0b8870900d604bc03687a7033220ac22d846100de018421c87f31bfe15946e98e1501da072c65b47f38e121c6402186bf02e201ac097806d0f4e066421a87f308aa20e473c47f388aa1c24230845b1926391a3d3d1730e32159c02186bf02e21c2422d846100de37fc723856519ee385238cc45501b2031c27b87090d7e117c2308043025e036406a89350a5239442afd0270abd1afe02186bf02e61c242918719109e083449a471982e6148c097806d00d6204235fc0430e1204bc036806b0d7e1c640cc87a70872213a3d3c6bf00d6010c097806d0e3206644158cc100de333c13087a706d60dbc67881cb00de01ac66780610532336c17580f301861d0406b80d503fe0f941f147a79056072c035811100c2250c77680f3105d1c6635f82610e12010c03587a71a0612e44a187f3106a3264088806102ae3bb439180010e31326603587a71a06010c09780d901aa07648b891368fe701ac38487a71a06098402181110d7e12e43f9806f199e035c06a836b06de452a4a1c06f00d6333c175882e906b01ac07b882f8532336a3f9c06f00d6333c03083f507e6336c67882eb01ee0dbc0eb8eed10560e6441747a788aa036406387090d7e13dc03585671a0e14a4106884e8d7f010c09786bf0a351c7e097851a8d7f01ac021816f198205b40378ccf04c204bc06a80c70d7e08641f98cf106de01bc0368517119a1a2c34983908d7f1154035804302da05bc660871f004e005c89f870900d6340c25c806f199e010c08882610d8a0a6435f85690dae336c68382eb01ee07642948943106a251c4a586651e320dbc3c1471f907215ac41c80d901aa031c38f4261808601ac13087a702e205cc67347a78e1201b40358cab08c2364238fd16309f9098664c82610e12010c097845501b2031c036806b09ee1c7c2b38ce7033a33a428f884e8e3f01ac036826119561c24021812f032e32e46518ce684c3098407680ef01ca1c2422f84550e3e38446a18cbd1b891c7e22a80d9018e1c7c33d84f88e3f1154038870908be457413080e51a92010c0368d8f022201bc6fb8039051e377410e80c7004e005c2188ee9026a165c15c871f0e8f1d1c11e4261808600e403b8c990f4e0984384846100da3644384846100d61c24021812f08aa01b40ce91210ace38d421ac529109d098637c87210df6010c01c870908c204bc037806d00d601840cb882b086a373c6c88df919da1fcc0e581111c6212fc2048260886b01ac021812f00da065c41586f90e421bec384845f007201bc0308dcd1b1e37dc3f981cb0222056421a843904c309843714c9783b22726294815884c309843cb47a78e12116c2308e288e131c24021806d00e227246c681710f4e01ac097845519de38b40ce91210ace325c71749c98e12115406c80c700e2009c00b8299195e333470c84691392385a666c455195e1e9c0218709007233440b88111199a32f47898e0099db409c7384ccd99a205c401c845500e2324c7008f750df61d141498de1199a35442348d52999b) (ReplayFast.packedGroup 6 0x70a8f1c6310ccd414e2c29052a3c3152c8ad51df86361bba836d06d0d713de67bc835ca3bb15fc31f8606a3b70d0c34f8370a3b31a6c59351a5819e46928ebc4d50ac1471e02188488043026401091bca377471c8dd51d5813200ac8c451d38d321a7c34d8b82a3a3162c12285a8a38306bc74845a38b4610bc215842923820d2c0a490a506d2092c7c591baa39f229445091baa383168c8e08509199a06cc2a484d522b947362bf862f0c0d472e34f869d157d168e45785a2a393052428d45a38b46146c0a48afea38f035c15b51c593d214dc57951c387fa0a341ff51c18b462bfa8dfc1e1037d46f61dd83bd013646d2849c0c5019e086484951bba36a00d48dcc1af231146de8db85370a722f228dbca190a6628a28dac35706b200d2418c831110946ce0df81c301f608628d8cc6306362aa28d7c31b07d13b4609a8ed103f1168e2d191ad8a1233340d98549234f13548d1c51522bb103c24b50f58c624552824c57f0c7e4124841503d827e4572757c5010d0a3aba2d1c5a318911d2635890f48b47469c6218c450c6240f42158bd709ca1d2462391a30b462eb281ed1a7188a18c481e8c4723462eb41cd8b5d0a360d0c0978c0f0d460d7c3b985150a021a1c2bf85db1881468e54f831b0742468c5ae43a1953e0c6c60786a307420f0c88dd11b0d95426e40984e5213540f68d38a9f188a18c48d68bad181e40f45ae83430a3604bc09f835f14661dec40b8e60a07b420482081ab035e08b481e83d706a20e443d6839902c9168e2d1895ea35b0c6c8d5d06b1e5546a631b8666a34f310c3129029188e1a648068bad0bb21ae4620880d101615fc31f87e71cc6181c8418e4105420f0c81b8b5ca34b036c0f78e988e931d2479551a39c820f2488d517f854245fa757ceaf0a310fb609f902287431abc1a883b9077608b40d581af07410b2e18d87630f220b1416582a1013e0ee40e283c303e20fb280ad04107ae40528d0c43b0295465e11b8699232d467e207849aa33b1a2c3d6519b98ba2ecc5528c4d16c6466618d8f95846e3e528cbcf2b228b39ac4068683228940d63409034a30b33348c25195827e146a8c9c237214f434485389b88cb3125c2848658a32308dc55143a187221eb41d08164a31f06ec1de518d96ce2edc1e48c66a3171ac42c88694a3130efc1dd8307056d461e1a18eb8a30b126c2079183883614528c0ce5b0a2920b63ba882ca2ff0f0c1de517d8d220ee2734ce690d6d45ee0978ea0a2f3142428a840f0862016c28b5121a24241c28bbc41f21ad45d620f9173825e14628b8c35107be0ee28b5c0f322a1459e284805d00b21462763c63f210e3b1c841516586a21abc34a46ef8dde1ae28b1c3e3077145861e48f94a0e741cc86b515fa0363baa8aec20b0389456e31f86a10d9145661a18805201d419e13c906687370d4482083d70d5e0e6c116838889df1b0c277514b887614cc8a586baa2a71e2c405514b90261f742d94ff583e23fd271dc6a91c7544fe2bc869b1cd544de1a186a90d0d44ae2bf863f1c093ace1e18eb2a2530cec1fd5121a14e0d8a889d11b1c81441e1a890ff8d620e3287dc2371f033e0472e4f2586863c9435d5015845a1eb256ed01515b943d613c8f56a1df1a6c35c50e5842e15c286ec23721a30d0c1ae508d883643d2843c57f0c7e181270bc1f11c2d42061a883d70775419e35887aca08b010c46144ef89de15b21b0d0a706c1406e265856ca02b18fc56b4ff78b3239a47554fdf8d3a2eaa7e6c3c307d106d628881b50a893f1e26584969c7338e45964fb1882a134c24b4f019e0220a27c9c25105bd366e2078d9a9f17010c48b4f8186863c927bdc6ad0bad386e70d86ba9eeb1a0c3054f4f813a396c28a8517081e04e401a4f41835e070a79ac0dd07c53c4e1cb83869dff1f4486b4ef38a663082773c04312593b16021892891cb010c4724e958792419a740c0431241394e31f8c4a9ca30f0c1b84e4786860d82722c6d30d89390e79a86ba9c831a941e486ca8407080c07044398afe1a6c21c4e3d9c4a36ae6d588249c770d0c7a78ea09c730f245634e359e4a1af23bbc7771d4138be40686b89c531fe43334e258d4218dc3644bc5978a18dc5df4bfd8c6218fc5fe4e1d8c6218fc5914e1ba2c220321f7cea1208a0fba70bc6d70ae53856651819e9c230cd4172481f903e1aea702c43b0b65380675586b70d3a2bf26ffc32f05c924c64988c029bc3398c6d14ddd8c623af26ebc77b06bd37568bb8e5c9ba71dec7504dc78c1218c46e2c7e3104e1b2a6dec2590b5136ae4078f2a9b4718dc8414d9f83ba03826cdc2510b51224e02188929aff1a647354d7b9fda18226bbc089033135ce591863f1661359e184865c95973aac72e8aca8e7b039c39e4d5d83da3f326a9c1d31f8d20f6078883c82971a840a54d5181e2444a6a4c08f21f5350e03390869a5703b47c047198c461c62684c20d0ae13416263908c9a070c04840480981ea20223ffc0690ffd1fd601b87f4830f077c0c34d0187923aa267fc1ef1df10b6607f82d899f70d2c1dc4cf78c42406a679ceeb092e1424207851899e316bc3704cef836633a62a28693077d22ce26e830901c1226e11b82c8912b225443e8621110522563148623133520b609783629003203c35c47ed9fde08dc7fb87ec8f5b0d441c44767905a)) (q (ReplayFast.packedGroup 6 0x3804406880b0faa398c01281b714d52e1e86b8b04804b0d9427682050dae0eec8c483c307be0094279856d0a963aec5854acb959620343ea8365246a13b49198a6b8a3645dc58249d78af64352277c2cb09de29ac91a8b870a361af420f880d0faa435c4eb4b87a46a04bc5c38c399d6a08dc5524b87a46a2e1c09f812f246a1af475a880d046e1f5486b841f0a2a1a2c87383c31bba2aaa5c3c12f18ca1a6470d8237154d2aee34c869d187929ae16584ef245a385c21bc57b0d7a10dc40682370faa435c20f85150a0242c453a44ef8596090c2779235160a15ec535851b083e43847004a6b827e48d45838e01101a1f5486b841f0a2a1a2c87383c31bba2c2a277c2cb048613bc5638b2915b229ac34f86b70636205c3ca8e3907d113be1658243246a2c2c8cd8b068597090c16584ef0d260d041ab83510a2e1454097813f028e107c2fb825d0766377c8a38f4f0b3e2e1c55d823716552e1e58492051551167e0d9854889df0d941659235048613b40f8820d1c52317c584857b187213bc5c385170a361a2c20f90e70b3e0f0c3ed879507d62eda5c3c365040a06f40db8e910776462469e83df004a00cc279849b1bce128c6f244ef86ca1b5c91a84ed041a46e410281650d8a48cc1d985170a36377c285805d093610c412e84ef044e158c26e8b869c5317dc16544ed86ca1b5c2b88575183a13b42b142cb9c520d44915923518be38a41a892352456090c5848c392242146c20f90710fa20b2a890c243245638a41a89235161230e4097813f06a248d41b191210eea107c3c785150d16439c5db83c323620fa291ac3650a1206cc8c480331a7548ce10281b7123d38a6121922b0c561b149198e991c5148ce121922b245a38a67148b08a4630714917c0ff1ef948b60d98ccd183a247a915c3650c563912914c6d321b1489e3508c329a77333469d8548a44b2ae411b8b24987308dc5544b878766364471b8e311c16180c5c38c3902a6296a837c40d089d13ce27684f320dd488e2bd860484870d2c12142cb976e2aa41658c62a4430d9490fc6db042643a61eb90e8a433054c6c85207a40e2c12900d0472411473e11b8e350d0610da8d2c3c907d1466e3188ebd1d560f0c4069219077145fe318906b1d5540d620f85649d330d9436d83510d2606cc80985490aae15542b4809d092e070474c801f01963ba2714cbb715522d9c631918d2331385e5d98c6116c60f248cd4e058c5e381263bc7d51c51275e4eb8bb2983b06ac8d24ab18636446a557c3ad0801275e5529201046208dc1b48b04933303342b145a38a96385a1b2c5a306ca26623bcc1471e9d0e9651f853718390d961b283a506820d2c1a88779162231dc5578b6f046e0d743bd881710f71a7c35c4779874a0d641ab83410d261de455885170a2a04bc09f8147083e40d4902887710f6275c01a8539084e2a1a81ac3a50d262ac428b8147027e14543bc834b06ae27a48e78539084e2b8a558cab10ef20e941a89035153e08dc7c08b5c95630e941a58aff074a0d2c3bc835115861a7c58b86930366404c2a4854b091245fa3bcc365074a0d2c58a87791561481e5b190fb1549481611b836120e145fe35d880d10161f9c7318fe522fe3aea81ac3a50d2648123bcc3a50d260d0411b835d0ef21f647879070906b40d42cd43a5a40e2a7c910921f232e0e922c7c58f106948861b29207188d439e8dc83b9077608b40d590e6a43f481c57f824382920d9c1d18242a43b06cc1dd521b8a6e291290cc2a10fce482240fc699103d10de21b859aa42f4354570520b85da03dc7605129872e1b648944f798fa20cf41b1835d025e1a0c905851899f7107c28d425386863de2121c14906d23a440d583672372090c129839519f6142c28b52158486094c01a521186861a943975011875640428acc7610f1d10de3ec843684c30ba4130511381ee19941778768a1631a7c8ac4f9587d63cb4730436586ca168c4ccd207187d1ee685887f687430f24318911286cb0d949038c428737030c3dc855086cb481c1d0839b06ca31242bd8aff153e303c5ae82370d460d0c1ae87790ee61f6434390a920e10d961d086d50b460d921d0d207133231245d683a10bee31121d0c631074126669038a9f240e26647ca85f524213e569038999175a311418d8f94a37300bc8dc4f9595fe2d747ca921396ba0f24624521195fe2d7411b90d10ef21f64838842517ad483e0a98535087636828fac14706ae3d3a1d2d20718910d961a583a506ca0d9c0db91f50d89483678890a2875f0ebc3458ea6a3eb47d4315499986962662905c41f0b3d3de611b8f789b8b3714904c57b0c0d481e28492058366404c2a491a523ad42f61a1823721793d6e7ad866a933305244cc5203a17e19aa900cc4d154a31742d087d1059545e60d9850922f215228ffc1b3213947f62098430a3f71064229436586960e941b251f98de21e4a8fbc0dd09ed4756084821901ba13ea767c63123551e6e767879a86cb3a441b251bb901a202c3f38e63209133ee1a591d5006a46ec06b83e319f547d61d69010a3e73d140e1c057038547c63188e40923f0efc48f83baa3df1a845e651ed863619a28f5c78b0fed0c4e18c8313018545ae0e7916a8d9318c435286c89d330f8c74c51e989aa125a8f3c21f0dca1d6415151e5875606827a2c1bf1e8a) (ReplayFast.packedGroup 6 0xe4c7584d8387263efa6bec0f709763b023ecc57b0fb21f8c919859a9ad318c48bb83ff062246aa6b3c05d1ad1358e313900c9a5f1a9477749918d4a3a6c754498d80c63d1a4c3c039022603b40d3921700f1260e0ec8521229125f6262910a92f312e4291910a92a7026c18280e0926b12fc2048440922f11cc7e548f3839e34aa466c6131acd22862c3861690ef37e41b78e2290af03bc03d48378b1a3fca396c1b30d260eea2adc4c7043a3b5a296c6d920851476309849688b704fc0cc443f8aca24da1fac3ab033d060e0c18934874f152c40f4395a0d21ae20c1c18312fa010c2f489168307060c4669237131a1a7402186b9122e20342fc85f30faa261c4bc89b904620e541d388a0872b0e5474343a7a46e263435c880d0faa26e43f3823710ee48dc4c689910c6e260a0c1c183246e26340a988570086245c2f989790aca0db620f91948443107c26f8486830748dc4c6807100da060c6d085370d3a0884097902712a5088642b806d00e236341d388a1073a23341a192371d6e26320c1d237131a1a746c3818307560e741d388f3119a22841a182210a3e14741b6812f06be1dcc7318d0113210db691b8043122e2634811897908b617a44be42219b0e060c1d388a1073a23341a183ab11e648dc0b68043122e360c4c6869d106e01b40358cb31e4a426475c83c7025e06640f885e91c8625f4077843f1fa5060e6c38d83246e2634036806b10ae14dc0c18ca5029201b40359237131a215c29b8cb31b06361c0c18d7d01da449c021869d106e22847308eb91c36202c342822100761eec03d852d0df21bf426289911dbe350c0308ebc830701b40358cb310ae010c41b80d901aa031c10c83f307ca0e8c1cb83f51b3222844668d8906da0bdc07781831ac600e403d90270dfa156c6d784c51a85060e0f8812f037a060c697872d104242ea6c3c06d01b203546c8851f0ac2364a6c1c06f00da360491c806d00e201bc6c19237131a1a7406c80d5073a0e9c46688a106860dd43bf86f50eea205c1af86bb025e147c813855b1b0d48e6036806f246e263442b85371b0948de2fd8f8a93071e0c1e1835107720a841599209130548ce904823105420b7a916c31107f533163148cc50b5144d67f982b322f93fce3118ff28e131a843844d5182de3542684c6d31a11061e08e81869cbf1abc72f4fd380ce44d2776c0651dd916b603285ac9daf16bc76b80609aa3072c8a447eb88ca00f403c43358e9e1bfc03b800504d1000e0ba8d5108be3a343f5801100063f4a027c04f04510c9e19a832701c148ae026808a9fff041404484f89e4304247904f6984621682708cfff0d7135c66b88ce702e23642067c0a71c21008604c809b019e03447b48020a44f09cc11749118a6e14e448852178e661bea870c69921c117462e88694a40f084c0e252058a9615c256ec42f15b94806852813f2125448e1b78d9499d326cc6744349869241526b2cd651972448c64f51f7827e409a8ecc4292205473e04c809b077d35a604e8d68a39707bc1dd51b9899e15828d8c2fd0606185a8cdc0c923ed45de1e18782a2af07940b2436786960d9a8aac1e50246058a6b4c40f006932968938d6922ae32928a4c11102b1449e6608cb302f635f2660c16f02e23302890c603054943ee20d8494a1cf0e341c481eb02c926660648998a1c326cc9134661837206ec0d041a9861e1982096c1a9037e077c096493d8d4a24f2845c529211538fe2498cf69c3f05941c34dd99bb238fc1f38e1e9f5b14440d88fad20e347a42a44fad8a86151424b81b11d093bbe8688eef127906b60d685449d771ac470b86949d6b0e3474cc1270d2938e670b838895bb10a456e4e1786a6385a714c1ed033d385e1aa80349c17133c27b4ca180ce328256ec14902750d3617c80f11f8104ee09d8369069a00d256ccadd15b1380672d80350272145a6f3c4e51ca937960d685489b571e044124121823e048434a4209819a037410c42038412080a6cdc0a7038133a634d8c3498731ae479591d8970f161c31182b30c2e2e1c61c81b319d20ef418781ef1ed134f66d591549a771d5439d4b878b0e188c15986170c3602745358b8718730acc2c386230c36185c26b8d9b09292eae1ec8fac970f22640d98ce9077a449c7d44acb83560ef2535c6231ced2266053833505c121a657d853315d51de6900888089df2e742998baa89db137c0f88574886f0f243c142cb85962a0c29c89d2859714cc29b89d0848706ac2b1402586ca009436d86c50c56090c1b2821309d9090e1b286db0d8a084c28481b3246a167c0df835722921de2012c2430596009434983510a2e14540a384ef086e10c4207859f14d510de16580250d26145428b84ef06a20d5c0a38359084e3a1424b859f025e10dc61c44ef848600941ab86930a2e051c12e82cb0d6a0d4409f83b30a2a377c4348acb113210c4207859f09dd22661b286930a2a145c0a3900b084e06dc8da8d3b11312b2e12182cb004a1a4c28a841f0c561b1474c86bd101a1f545c348698136025c4348e0b057e352a277d1cb0d762c14406857b0faa485a012c02509de0b2c2fc8aca941f2cec5078153174d2b2e91a8acb239e2a92565c6bd101a1f542bd90a3046e43545424a6b94d61af440687d513ae481a535ca8521f62d02012c4ef246a0b2c1218acb09da)))) (q (q (q (ReplayFast.packedGroup 6 0x39fa969c45501c6348c83181051a1e324469292cf830201fa92ac4bd1a453e460f786131f2109f668c827d1a210a461488d109def01ac08180e09c73349c95e8d2725421e64040816d01c6110400680071a3201e41be837b0dfa344c6a18d1a833307341768796831f024c1798f048103020477b818d831a3462042c4b9096e12f468f8d211a5217049054081831602040cc8d228103063c03684b9096e12f468f8d211a52027420a920b1d06021435885d3010238e277bc1a106fa344c648816d06d602cc25a8d2503420dfc1bb837b1a36066469184b908d2347c03f91fb0df216ac92a419982be058477b810503313bde0b0806d02da0dac6928ef7192206841be837f06ee344c9678d1f08324b4623c8f96a4ab3b7c92a52cf8166030425a8461097e131c6908d29013a03841848d150446099c769807e810b12d404e84b9097612f468f8d271a52105422580851f514b2e68c837d1a25415e20990569ee707b40b24811843a0bac25c806901ee137426b8d271a4202544088d0f039e3c1478192c32595204604a84b900d24b0c40887a11e063b24782826703b207541b58d0b1ee63432966d2c31a2e03dc01d807b0df21e649548d2909ba135c6938d2125974af449a52c982d6342a408c409097e24d422188111a5216bc871c28b1a2520469648ecb1a16077c4084ecb8a463492408c101031605948ab816921c6006c686836b06060c3c184830d1022345c68d8d151a26348c07b82231d954b2626e92bd1a4d4b1e078807aa58b345c14bc2971a314b0e22e8d24a5830aec19052bf86fa346295ec51f1a490de61bc8d1899b3024c66c446b84da206c76f800108d54aee95a92aca57316bc2638f030e9a110c95bc01300c14ad607b82f908be33c2959c67109f112762a0849ca563024c0488d15255f0edc68647c185d6019c40e87130ed2086c11187c10572345432483b70bfe0ed48c452ad99220a461488d189f8b00040058fc49ea3342c8328f50a5574a7468c52a99a2e0bbc07b845f19e2344c954827d1a314aa668b845f0cca12e407b8d11007601ec38192a78f6a13a2952c2891a314a8e0f592a102c6006c692845d08c2348c4088c90a54334640c78c91253f1184692529d838e4a74687818d02d14a760e4904d1a194a6e14e8d189def063c68c4d899dee0f9c0e68d8885af0b5c91745bb8b7e16ea6e7c475105535e66e78cb902f235e294cc5790b6d357e0bc817f0302357a78dc0ed1e354a5e24f8d20a52b105c28a415b8396148c0ad5293897211742745289a5120b8a948c1d10e6e069a7a1c0f108d213a47a18078a51f1e742d6801108814a361df81e7077148ae3488611077d3dee2c68f7aa3df04149154fd18d4647ba0ccc1a11fa206624abd09f12ad4a2600c802b25111d5e07b8756a1934324680528b812e026c799528986660972856c09701361b0c171500d8c463e92010c02d003200827d7c09b01323eba312c625201940c606980d1013a026c8564cdd879233727acc09b013240c23ffc7ff1eb2330a786cf0d197d4a1e31390289baf435c83987db0d02375a942c69d1cd339a486b5283813602747cd4dbd8c5210bc6de5281937216d4118825f053d49fe12f85b4a4fb0fcc67f4225843a08941ae426b843a09aa78bc69f1e2e434293dc68306b949e63cc87bca4ef06cc840407d80fa49d67ae8934a4e703fc938c4cb09f149be10985708a0f0acc82040158a0e0052766cecd0b311fae07887eaa4db066414e819aa4d727cc11b8a4ca3cb082c8f252698d620e42906d20d1101499e311858d0c2d41b62bf862f20d949961d68feaa4c70c443ec52618eea3ad620f8eae871b0e241c681eb1d6a05927c7c2371069007600e8f8ea40703bc77d4e6b846239aa2d0d2030b41472e0f491caa4bf0d141af525d80c603bc17480c290430f9c17688209da304440e58ed0a4b7016c28a52598c62181a892c4dd22493c8604d83091e41495e6d78a5ea4ab0bdc1365253a33a1452678c4c719e14946072807aa233133422846858d0a14ba864d1192191493e2b681090ae149361ca866aa49700ec03c5125861e19726c4c1fd0edf1d043b74cdba24a06040ba8d90995332a40c081751b1132a6654817719b5492601b80a2a48f045c0ac516d89aa45b2922c677021613e2921c473105d490620484bf088548fe01b8078a47b1b6c0d085710332145c1cc81ed2477049c0b5515d899645728a0c01b2281431e02e80350852431a91cc093012234c23abc21f05761d5a8a0c03108613bc60e58ef102ad0d861b091409c4337cc1b78e20a46f188c72252338da615d2916c0f503f146ce8d981df037d455e0919156a417134c20a84529fc73f8c221800d00262072450c621114145de032806706e94516882829ea24f04740b3501b8aaa406c2a14835a24e19fc41a5127a28a1ae2885c3c30f5940461059010a18f017412e4eb182923ac220ec68f0a8a152420e91e8a17f052481350bb8aa2069c39987c6a13318dc4dc8daf0faa0f0c3fc90c6a0d313942128fd78cce42fc2cc4f478f063d1c8d54fbf8c6241cc911849f0ccd3d1e1e1922c9e4b076c25d8fd69ddf12ec0ed920a9daf0f0c12f83889d831f744134ebd89ca46a203ac0750d6d3aa624985429d3719a40ed83cf1af93a1e2bc90d49b5f368c78889b89b330e6410583f89b0f) (ReplayFast.packedGroup 6 0xb322eac123024a049c3d58cb51a4216ac2e485d51a3d32d630983be8f57057c1bc8d1b024e049401881a90b56172468f85d5092e34822eac0290046003c0af80e101c60de468d82871a26048c68680bb097e17340e48d0f2536418c96186e119211736048881b1fc60dac95142b786f634620afc15f25363244077826e82bf0de468d815f1a320dec94e415f896a0a1c68980670246343404880bb01861c4c78287371d923c0c15b8d2902be134c2658d1f1a4616bc95b84b52586110a0afc1231a1a024405d84b5050e344c03380c30e6e0adc6948f051e0603341bc8d1b021e006c6908cc31a4e13642678d1f1a4616bc2048f4b0886324422a92a302be022a15bc10f09ba0ada1bcc1250246405a194c0230052003c071815b01c213446914287a57e049c092802f04f60a1c68f82978b9a175434a4287824e0494017827b052e34a40918d0d01760de41438c910f560ca40ea8d27099e348c14292a88f5703bc87c4329852e0a1c6488d29098e01a404883290ba10de697280290046003c07080e3024e0494017827b052e34a426380690246343404880bb06520de42e8cee5007609f21bcc0290046003c07081d50392349c687906320fe4aa2194c00f02da05a205dc2e7065234a401780bb06f2170c13d437981764b8c68b82ed06f1172e01885d325bd0ca605d82ef21f10ade6618d26852f172c2e840bb85ce008c014802f001e344c17c82eb05e234a468b8d1501760a5c15b83290cb90a5e68982f11a2a0bdc68d83b701760be4694800f052e0b366938f910a22158a14bcd1305e2345417c8d290c2634842ff82f71a360edc68682eb1a2e003c01482e701763bdc64880231a06343c060810f0062330c39a87390dfa1eac24580070812347c4158d2508aa20ba05dcd1305f234a426b8d2109b6347c20484dd1a4e008c1788d1505d6345c17b8d1b018202ec05b810f0062006c01491b5076e343466187350e721eac24585ff059a344410e86e500760a5a656c1db253a0dec68d49c9839e39fa3f8c4bd098e130c6918d1f1a4202743f8482f81da200e0c080788e570bd489045ad8b5a11021c7c6d70ae907767cc840d2205003e975800f105e348c06dc4691a49003e4178d2302b6003c25d8d2701b632d464840db9a4a4a94689882f1a46003c25d8d2703de346c0f68d0b06de078c68781e920b2056c0bb89c91de1003e0e381dd1a1e003c68d81eb03ce07bc68590591a4e200c69285210e560562007c82f1a46056c06d838f1922003c0ee8d0f254a344c03381c705ee030c3a089c925da07fa64bc01f011527261f392c4900705dc692400f905e348c0ad92a51a26024405b8d0d03ca079c0f48d0b1a36349c970800e871f0774687882f1a46056c9528d13071e024400080091a1a07940f38d0b1a3605d46568fce871f20bc691815b01b64a9468981c70e160bdc68d81eb03ce4be46858d0d20b201fc94886fe83bb20bc691815b01b64a9468981c7253607740f08c911a1a346c04882f70e15056e07892ea81b74bac06d92a51a260bdc1328d1b25f23b541c740db8b56036c68f80dd02b61f0e7c28d1c82b700f497b40db81b6056a223c4571f45056e4178d2302b6342c0ef81ed1a4e34942b7845d0a3e2f2206dc82f1a4612e40ad8d0b03ca343404881c7254a344c03381df1a1e03d40f58d1b05ee3c1478181ed1a4e037406d84551cfe198c692851f088e34142d5865f1a51056e692882f1a4612e49528d130a46056c687929b03ba07846488d0d1a3603c4401415b8a4620bc691845d02ee056c395c72b0f8614ea0adc177254a344c0ad89c925e90a5e14b8c90905f4bac9528d1300ce071c7708d1b03c207ac0f381ef25f2343c6858d0d20b2349c076809125e6325c68f92e91a320a644178d171a3a0bac01e8ee4a5d313242608d2925d2348264bcee11a36079c686809103c2343c07681ef1a4e07ac685905925f24a9468981c7098a14a464b8ca11d1a345c37f8efb25fd4bce22a847f08f2347468f803d195a325a770cee104dd4ba620a882a9dc34ba47708d0b03be343c07681c707ce07fc9748ee11a16077c68780ed03ca343404881ed1a4e4a9468982f700ce071c39d87410f2e0cd426285ab25e6347a770d2e9254a344c1b782f725fa3b8468780ed0b623f0497d52ff851e344297ec7291d924a94689836f038e45a441d80ef25f734441478d169dab3b5403f52f983c207ac68781751a154bde97492a51a26019c0e38ee5012234340f281e725ed32d69528d13038e07b40f781e31a1632d468d52f79ea2346a97ac36f1a3532d665a8d0ea5e713049058d20a5e3419464852ef81de4baa4e4c1c703d6079c0f78d0b20b227246934ee183be07746858ee11a190e3e0f081eb03ce343c1c78d0a86f30de468d4445888a3472976d2e925d74a6c64852e99a4a41940c081df1a1d0a261448d12a5cf14a422352e5850e32421c7c38f1a194b8e1408d18a5c3148469252df89b6114a96ec1eb02d54b6e083867ca1f30a1468b4287850e3462137cd1702bb0a6468c400f83ae01941b7815d1e0a3c643a6800f04dd0576004800b02b91c9e17382ff0602344c68d822306de09bc39390f8a5af4b5c0ff4e99824a3a62769ced300f54b661f88cfea5af05b40ba92d582c6342a830c2e920c14b2629492c8a59b4b346484e7f8976)) (q (ReplayFast.packedGroup 6 0x2ec25f84b91a42348c33888cd00c102ee0958d1725de057c68581d10122019405d810f1db904ae0098d29254a344c0af8d0b03a202440428d1f0176043c0118029001e0c0c194812901c23bdc083810b1922343c6918175097234648458eed1a4e0dac1b792d91a3504a60098d2902be342c0e88091010a347c03280bb096a135c26e84d10e2a34846938d230f46102429492c3088101868da83be80274a94689815f1a1607440428d1f017616bc263801300c2345c977812906de077468d40618026021468f92a51a2616bc0af8d0b05fa345476587268027021468f92a51a2616bc0af8d0b021e008c014800f0026038c0ad80e11a46133c2658d270ffe3482009c0851a3e131c9528d130b5e057c68581d10122019405d87130e2a3b243d181290256345c14880611922004c002844902a63b92095c15f1a164a946898d19010a347c26381d10176024403287131d9216bc14691091a2104a60428d1f098e057c68581d1017602449528d130b5e206a042c27703624a6c64882770b56074c0af8d0b00620dbc0428d1b015e07640e8814f1a4e343426c812902560edc68a8cbf1dbe1be41bc807e810b057c68581d306de346c05d82770b5602140ee836b001e34641808d1707e20f8a180c2770602136c05d92ef010a16ac94d8c9119b234540af8d0b03a60dbc68d8031076e3434225809106450c0605d92ef010a09dc2d58cd91a2a057c68581d306de346c69483010f82024495743019a5200c433292d11a45077618083071a2e34549778cd8810b021464881d302be342c0ee8d1b06de438a0eec085192212d401880230052003c0ee80e1061e34a4737925483bb021c08281dd1a4612ec693408582be419404280b3096a00c403f8455089506c62e38d12810b06c40428d22836300c425a810f017e057c68586f90e420564225800f1a4a148469381b109e2157a0d8c6f91dbe02cc25a80230052003c07085cd1a260c2c4a98d1b036234522e6c2770b56074c0af8d0b0046003c1b78cbf0b97346c82d8d14860b127c8788d2084ef00c413b845285ff0edc68a427782be342c05d810f096a136426984cd1a4e348469181d9012a056c13b83d50f3909de0af8d0b09b24b8469341d382be342c05d810f03a612d426c84d3099a349c6908d2303b202540ad92e11e31074e018844b02be11540e98e8d0dfe4a6c64885cb1a2609dc68b906525de01fa13bc00f04ee0bfc3f883048b974a6c64881d31d1a1bfc3948ec908aa02ec2e485cb1a2e02cc13b45cb88aa02ec24ec49d00f5172642b849d800a099a0e9c45502be342c2e58d1b093a02bc05f81d11a1a04a409581d31a26172423c8d228b9309dc68b80bb0062114c2d585c904da34a43a98665254d074e18581d2893b057c685810f0939172e0af8d0b021e075c24ec15707ab4a6c97842979f8a206a13bc15f1a16019405d8031052e0bfc18082fd1a26346c68a81d7012609dc782815b1a4611e4225429782be342c05d810f0062008c014800f01c23bdc07181071922343c0ba81cb02ae3bb4746809100021bfc6868079025204ac1bc41d38052008c00780e102be342c01881d9039607446938d0f1a1a3f74094829708a506c60d88d1703a64b8c68943058b9634a20e9c15f1a16075c049806501760dbc0e984b509b2136c0618d271a521e1c7a441d382be342c1b782230362345c0eb809300ca02ec01880230052003c13b87590f0a3c1415483d50c8a34a4181829b01c232440838d0f02ea1d420d8c15f1a16075c0498065017600c40e98d0d060a348424e8d1306de173413b87851e0a3f6c25b84c11a1e348c69381b11ce9173625a84d909b6424469385cd1a5112760e98d0d025604a40af8d0b03ae01940178297093a037c25a84d909b609ec8488d271a520dac2e6c7891e9112760e98d0d025204ac14b803108a50c1618283c1a54a344a182c4d303a634340af8d0b03ae024c03280bb021e00c4111836f04ee1d643c28f0505520f542ff849d1d86349c3a7854d1d1a43b213bc74d1ed6324a0e9c15f1a16075c08781a702be342c0eb809300ca02ec39a87370dfa030c0e98d1304ee0c3469484bd1a4612d40af80311cde112c648845520ca01fa13bc4b50062008c014800f01c2114c2e98d29097a4b4c22541d38e6a1d34111836f04cd057e0af81d31a520c2418781230781074e0af81d31a2e048c18082fd0781074e1828d1f03a6344c0af80df006209dc229430583a6344c94d8c9100c6048c686815f0616346c1828d1525de043c2638d5285234bbc2d7915105210de622a8818865b1c2c4c685ab007a1f0a0e9c03103a612f42638d2325a2347a0e9d2ef25d6074c03381231a1a024405d8f0502be037c018832d1a3e4a7c95c432d88a6112c2d5832388aa1c2a0e9c15f01be032c0918d0d024e049405d8031004600a405781d503a6349c68d8fa925360c2c6948c911a260c8c68f8287a53e33c20afc127024a00c40af82871a3e0c8e7448452859b34842d5920a850f0b3469480290046003c0af80e101c60de468d82871a26048c68680bb0b5e131c1918d0f03921732191c0e32536418c9618cf119210b360918127024a1eac166922b0d290b360af85d50cbe198c0078123024a0de468d87ab0052008c07080e31a1a02ec0878385077e0f8c1f2832d1a2e0c8c3b587331986) (ReplayFast.packedGroup 6 0x33494d8c91010209ac691810d08be085403f86f90ac238e2040c12b1a2e0bac94d8c91005a347c009800f02d60594040802b01c64a84370412b8026003c0b5812b056e346a095c02b0026003c0b5816502da0dac071929b192204ac68982f71f824bfa095c013001e4afc0b5402d8026003c0b58165010205b41b5802b01c6033494d8c91005a348c831810b1a1e068468b837d06f60dfc1bb8d131a3647ec17581cd0b5611aa016cd250026003c0b5816501020dac01580e3019a4a6c6488469005a345c0838d0f03420a041bd837f06ee344c68d91fb05ee07342d58296805b4a6c26f8013001e05940158311031a0432015c12b1a3e00ac01684d903ba349a016d29b1922057c832812b1a3e09bc9528d130056057c68581d71a36003c0e88d0d013201c40ec8d271f5234a40168d230cca416c68a82eb25de05743808771258234641498d1082bf00b4691812b1a3e09bc9528d1305d6004c007816b02ca0dac0b6815d0df23b7c13685ab02bd05760168d230256347c94d8c9104de4bbc060807f1a3a11540adc40d089500ae0168d23005604ac68f826f254a344c175929b19224bbc0ad8d1d007a11944c68fc5012a0b320adc02b0256347c13792a51a260bac94d8c9125de018c206815b1e0a0254690815d0b563f1413bc4551d0505760958d1f012a34842698f8482b704ac68f815d089605740168d23005604ac68f826f254a344c97784db09a634a46908665012a113c2d5815b0f82346a0aed29b192209bc9528d1308aa0572060c03d08ca4b1a016c02d050e04ac68f80c10b564462060c2771a4234a40958d1f099a003c038828701820a3482d8d150c064a94689802b04de0bac65f87530f9a3cc432440c184ee348404a812b1a3e1334015807104de4a9468982eb25de003c0608cd902b6172a060c26f254a344c17592ef04ee348404a929b192200ac0958d1f099a0cb42d580c11a49056e015826f254a344c175929b19224bbc0318013001e207440d800506d60dbc772815b1a150a3668d84cd001e076c0e68d271a1e159c2b04287825611e468f42778256347c23c812b1d06347a015c2770056348a13bc2871a4e09bc9528d1305d64bbc94d8c9104ee04a468d812b1a3e01c425e84b71a52348404e8fa8805704ac68f802b1a52130c690828988f23a0a015c2871a4e09bc9528d1305d64bbc94d8c9104ee04a468d812b1a3e01c40158fa8850f09bc9528d1305d64bbc94d8c9104ee04a468d812b1a3e01c400784bb099213046918d291a420c3c77a42778026003c0b28013001e02040b5414f86d6004c007816d029e4b52135c5af04ed04ae0958d2304d609de0168d2884d74a6c648826f254a344c17592ef050d04ae219826f254a344c175929b19224bbc00792b50256117c25c8d290dc216ac1358d1501360c24070806d1a1609dc1448095106634842fc8c948513018c3cb8f05131a1c3c37c874d000a01fc0a9826684ef075c13b8d1a84d74a94689929b192209bc17584b925de117c37085ab256a34a4219812b044609ac68d81a902ba17fc3ac82a884ef07646938f9f0cde19b4362426ba54a344c111809309724a6c648845f04de0bac97780630026003c13587971e0a1be43a6807f04ce05b41b781651a1509ae94d8c9108be09bc9528d1305d64bbc009800f03ae342c13582671dbe1be403f816d02c909ae0eb8d0b06d64aaa0eecd19195a076468541d388be4b1a0b1c26b00763b4a0adc16d02c504ae68f8d13025634440e98d29256a4baa095c2eb00d2056c25a8013001e4aec69484d709ba3484693809508124b0c09587130f2e3c1476486f91e061104964836b093a4ab2095c013001e0764685929b257a324449a87a10f463b24381807f093a05b409541d38622204496641b189b2057e229840d1a3a105494b415d85d64bbc009800f0dfa1d3403f85c902da4194095c36b02c504a668581d71ea1030623084671a3e157468e40858b0e16a2016cd190512057468b8d19010a343c977867100ce0bac14e82931922344410e8d2503023bec37c86ff0eaa3b7c3a08269018216ac68d8f9f20c2349c68a802d192a3482060c181017707347af40859a4a0424977867109a202ec0948d150df21d540608d13061a0212094d29b19221344009800f025201fc0b6816520c904a623384611a3a347c2e08f848183004c76f8cbf1d8616ac1b58f7f1a160dbc68d830f0cb617fc7b240bba5363244084867109a2003c04d83091e4219f403880431a16347c69290650a4601fc7ae89351a42325430985ab22ba1112042c00f00de170c4a9827f0cb6345468885ff209d01862068dce805b073c84440299a1e32440ba80b3017e0304014806f00c2344c68b8d19005a346c96c836b0ea100b605980bf00de45a468940298056003c01483031ec500ae009802b003200b404e8d21097e347c2e08479089901860ba80b3017e004c007806f1a261f942d8804306d6346c03f8cff0dfe0f943a092d68053343c6488d17005212d400780611a2602147f485c30cbd021625a800f0abd01860148175016602fc0608013001e1f942d8836b1a3633fc1f280611fd24b5c7cf87410b560cd2030c4b50ac100a6186830f1a2616c468d402389aa150424a4013802606bc6864013805204ac68b802325de04a40098d290346021468f80310036))) (q (q (ReplayFast.packedGroup 6 0x2fb2563c2b3114127be349850b0a1a48547fd49879e02368a4c1c4d7092925f60bb8c9a8edf0fac7968f2a863f0904127803483ff03cc18f876f03fd0c360f8920485e70bdc1798de884f7395c13d830d1141050609292dc826f04dc0a080348f1307243c445cb8d42172a1f9c1c907e5254e26292e6919b03d494948b18d364a6242bc09324b920ce0f18fb68f57085c91e402f805e1eaa012c5970049204636d90e48fff1b6c93744478972111a3fec0e5247d1fce01b92508fe3135c46647e582e6260a3e6c51f12f90d4e35a83528f87023c91c404f80d6013a3e0c4bd22251ef634e914a8f73078c3f947ab80363eb23d0c17319810d4e34c8ce884530d4c8c5405980b208a23c4c0e703f11e160e892468ed70af4924476980ae103c218475183ce416a39ac68b195d1ca689d8e2a8e4f1b4c2b64711881a3b8a387c1531b511c2e19c820f08011b3e284826a8c8b2c443678b2b0c8a17ec57446458d9e2cac32283b113de1b3c5958645073e2b1c22a85e70e15191632286cf165619fe36986c08c8b2be43878ae90d9e2cac33f854b0c8a2ca43568b2d164210ec2e385f116351c3e36785fb16551c2e5748b210cfe2be4385904b241d1c2e3678b2b0cfe07b43858e5f1ee20592385d23b1f42145a380c6db1b720a32367c6cf16591b8683586b88cbb137432e46cf8cfe152c66a83c3160a19fc2aa88b123fe06cc1dd91f519e519fe6668b048cfb18dc3c146758c6e1a842dc466f915e4574801466d841a15ca0a6c151029a3b6a328c5372431191632291850c8a400c582464f8c4e39da322c645203d19262bc85b28c8b191436b86750ae919165828555115e142481381b70a92103c89e46038c520cbc7c945d5a49e13e42b645d3846e44b22e8c5d1191618fc64745d18c6218dc64345cd8e961c1c7b645cb8afe18fc2da45c983663d122e3c5791c4a3b040a545c38c6231dc86b43098c361854184865e8b731ee433345b18c6e09f22b0c2b5045d157e0d9918882eb36ec6c08175198d0c2e14f830b04f5114e31b8452810b188404244f18af2208c41287d50fae4a021cac69b072a199a26dc2370faa1dd493d859a893b15dc33f90ab0c2d11ae75383b1216911962848f7888a71ff4367444d83de070426e81b30ac5000e25c80028893072c0fc444582fa011a1f9c17b130d0fc63189208816714ec3de87bf0f321cfc22080bf016607e21eac4c50a3e11041e0d2790a750dfe0e08053037d06a638881a907710df6311895e86cf0e8c1b3437b8a22143c73643798dae410a1bbc61b06df135c87e436989ca32c219ac55703590cb631182b305c50bfe6298e53189905160a282fe865343447528e408647194432743079b0601646c343058d3a1a6460d43018bc6316a17fc25701010bf626f856e859b027426a907c85871b0c1fd42b79b1e35bc0b88ce4852f35c414b8d6102fe32aa14bc17902e6327a148c43b0b710a3636d9018850f16342c385fc8503189c27c427d8af23f5a137ccdb1af109b61618f7706b909ae1a88128842b18a42d441dd8c5a22820d8c4290a29063618e911082bf03cc3b4415d8d1a1a2c0a4851906d2107c7b4414f8c46499c16f862d218904ae362861f06c904a6809859f2396475a06dc6230566186a016c6910d120e22015c4bb03b61e5a014c0f51f75004e32b865f09ae186a007c3c11a32003c17582991a2d003e016802b01c64a6c6488013029e003c83184bb097a04ac6938d291a2604a468c927d1a35003e009929b001e00ac08680291a42036c1448d1e805300b4685929b09861304014400f829e004c05f802d1a1600ac07180cb25363244007810b020e1fc46918d0f1a5212ec09581751a4e344c68c92d922d2346a0a7c01306d6053c68980bf005a342c01580e3253632448328750829f036c68f812b1eaa348a095c0db1a3e12ec25e8d271a52174c0d840db805a342c015929b0972131c2628d2320c600a669480291a4d02061a58368802704ac0a780db0df21d540168d0b03a234340ae80131a264ac40408d17076e345413e821f20c1053e0ae80131a264ac401580e32536324403185d080274a6c64880131a22087401580e302ba063437c8edf04ce053c3aa815f1a2e418468a8269005a342c95883b71fa60744686414f8026344410e818d0df23b7c133815d0056038c94d8c9100c6053c9588796831b004c688929b192200ec016802b01c6419403b4013805a4a6c648906502ba00b4685929b1922004c1f2818d0dfe07743a08d0f03963c6a0c6c02b01c64a6c648807701b600040c641dd87e63462009c15f1a2e05740168d0b00564a6c64892b1031a07440ec81cb1a1a349c687906301b61be476f80131a3e4ad46948cff06d63b0c17f4013805600b468581cb1a1e418c0ec8d2703a2343406680c7018a004c0ee83051a39077602e840d006a086c13485ab1f09036e015802d1a16072c687906301c64a6c64880db00fd06360af8d17005a342c01580e3019a4a6c64880630f2e3c147728ca10df21d34002807f04d2115421d85ab08a2347a0afc15d256202060168d0b0056041c68781cb0216348c071929b1922018c3cb86f9010105760168d1b0056038c94d8c91254a04a4689412b805a0f52040cd2508d24b3a016c013001e05ac965812b005a347c009800f02d605940b6802b01c6) (ReplayFast.packedGroup 6 0x8841d48219018e17ec14985e910b621744d880c109be24ec34e8e610a6e4934409880b062e0c743788e630cce058c22188331b8226dc66a863b1a020f3440d416380e201b4035816319fa14a4659416380e201bc036855b1c0636846f1815302c5156e037806d19e214a46c2444380e201bc0358d071c1233c472643a9924a17a44d643958bce17a449440c18086005c1ca80c1127617a448643958bbe17cc48e40c18182050c34e86b9102e1e5414c801704320e542f4885b1112050c14c8017052617a443f871913510e560a1869d0d72205c3ca82990432010c8e38e810526222438c886e8183050c34e86b9101a1f5414c80170432010c038806f00d60ea48e3891b0a6e428c83983950c6632bc20284430ab61e8c6678e070e0603021cac6b910261bc41ca8666875301c40358487083e41cc2f48996872b1ae440687e70086246c2bd8b2b20e5088600b80430bc617e448e4017872a088410c8143108a01c4036806b002e223443089a10bf20a642bc89c50752221441888588753088444680170bf227140a1829305320e544d083a90e3226f2446c5fb002d21664448ca91eb61e3c26f87d52012121a1d4c07100d618bc64f87f90cce137c243841f069f12841a74017872a08842d582190286010c06c80d7018e01b401380171d8a471c48d85f707520e7c492889311860d0c896823710de24340c18153246e3a0432d8497086213e43178da71b3a127c6d64395844217cc2f88ec48443088442c8395111a050c14c82930086246c34d86b9102e1e5410c91c7111221bc314880d0fce0b7c15091cd0e322482446c5f304422164421839491132114036806b063632a466548438b56036406b89a50cbe18dc421893690b3088402185f90bda246a1cac043124a17cc4ce4221844243bc40687d50af2010c2cc841f10b217e41ca4859915e259a1cac8af1225088642290ef10261bc440687d50af2165c35a85ab00e201ac33189b90b3208c420f822106220c6c2fe8395090d088687788130de21a6c0218669044244ca1cac4df072a46a431788890e32270242ac0d9018e13ea421c07100da34f4472851f0a4236923bbc69b0c5e1b82278d0731d6a1a1a22dc41f115d0f8e3148e44844301c403585650442493210cc18300d601b422d414384321ddc0a188af10a9050e27882190eee21840a1841f085621642b2885b04321ddc427806f00da21941f19107108521de036806b041a067a39ac8d30aca235a21fc56511590fbe0e781f884330fbc0b6814309e2211406a80c700da01ac21f89cb04de336c10c873511be0f8c4a34735917201bc03683870e6a441c1e1851513620fac21589870f2226844e28f790dae45348a343e3908a035c06a836b07920f8c476443f80da01ac13780d701aa01bc036843f06d60f8c44688771b21223606b80d5087e0dac1f188450a6e01b4035894b19ba0f240bc8d8a887f0354036806b052e06dc09783ef087e22344718699123e0d0475c8537119110fe036814303e201bc1c3873507861454883841f08560d4c47f8537087e24ea47fd00110890fbe036806b02920a5a0a1c84509e2050c1f781f11d8a1ddc47f91c6920714dc48648ff80da01bc1c383c300863e544864777827e33621f7c06d00d6067c13791c68287010c48688c3108a01b403588ff07860fbc0a991c7028606740cf8893025e07c43bb43ef8086230c42284f11d8a01c4037806d00d636346558d811b2214dc28f91c70306364c0a1819d033e159c67f8893025e07c46c78d95256a0fba47fc043121a211447683c9125923ee2918df891db01b44768d8b0a46388a278d11f0bee17c447d85fb108a01ac47f86a50086249448d89031c82209c37886690622179c278891c920701c4037862d0c6e18c448e8f7b124123b6038806f00da23b247fc5fb1dcd23ee2fd904491ef15e421d8599135e052a476ce211b2d23a626f924c908b211448348e580e201b447b4845830623a442288ff0cc6036406b807100da23b447285ab0c6e197c47bce4f0a5236c2472c8fb0bd22392476c84511fe23dc48186990d76202c73188e51c4a23b247bc5fb11c923b62f488fa908b23a447f88e500da01ac68288ed120614dc422845b841a116a476c6d30bca15b447d84df0bde23dc2d8841f115e23b2682c8ff11ca036406a854b0ac6341448185e511f6389441187d5115e17bc20f914311ed341629b91f7108923fe47f85f911c9083e1078d9a9a071a4c20d8cf3856a0efa0e1c05b038533a6159901d077a1a441a881ef1df23fca66cc06b00da06720c2c1f51c8603bc0c24cc38c66138c3334cc18c5e32fe595866680b3048428980588b5b02646cf400d8a464a3c00685ac996b023c04a8d328a7b14f426a90fa995f39243328e18995b024c04780951a81144634a841b8a22143c01a434988360d22650c4bd0cca13a215dc6b9101a1f9c37082bb0c0d327e3ea87e721ae12948654c9b8d3641b2649c0db09ae3fca648c5390a6628b2588c1a5242e2c42647c6230b2a0ac430b4c7785663cca28ec4d70a3922ce04d88b296a7024477e47858a421e12596cb4316da10ec5a944fd8192037427e4b2b893e1812594ce5d1cca3902590d0df1fda47322a3c4910a8d2c6e8da891e8a8f15542a34b11807203b40bd8076960b024c1748f0495f3042c27e4ae9a36e)) (q (ReplayFast.packedGroup 6 0x20673b80810c462bac60183430af641cc0aed0a90d0d02060ae808092430cbc4d283c304990e8e4cb880d0eea1a6419783a325161c64118824f0482248483a8e47109e45d24ded00d0ca926865a588c1118a26f433487831a7a199c17680f71e4925fe1d5870092df18ac73b491d875626821d1c34b074625fa32ac623056620dc44c865492272d142788699031a0d9c57283431d6e04bc5f28213222e2f6232ac6530caa22b456580e089e306345fc8b4f0d3e0d9c57783431f1e265c549880d10161dd441a8231065e1c64603857b09e1240e74f83c313490d9e0c6814906cd078641b831b1511063648989c5120627040f08b8f17be3cac4058e631a023904264862d0792205c3ca877d0d3e0464440891d1e2e24f437791db046a24540ec818c923b272c4b78a6083c306cc34f8f2b101a1f9c0f08b99159a465c53f891d078617d41de848905420acc7f28b96923b3cac4058e630f06368c440862d172a20dc5cb41e19016398c40687e70eea06cc0108d010a96404c67790030d260a84244921d123e3f940f0891d06fe04bc00b8ea10c8927be0b78ed093972b9c41b8644828b0d2c0a2901d035e210a4e2c90313822e4c1e4891315ca0d0c5ec8ccd0a12152c40f8991219205dc7538a1a935b18b4118832892270084489490393821a7c5fc8997101a1dd44818aef1d4204bc4d649038042240a4e0cb4516962d3c5a08ccd0a9642fc55e8d3d232e26f45384903869605247fd823120ea107c4818518937b18b431b8631168e20dc5a449b784623fea110c217044126c62498614935b409c5f149a98dde18ec8b549a58db63c8a4d0c6db2165267631887348e03084c85087010ffd09361268cd4932f1ae4795869f169d25be18d91a492cf194c32a80e0906720cc7ec412ba29a04aa12bc84f0a2d031e28c80c70a1a142c12b824700692436192833101c10c9e0d5832681030d2c0a4890d0101252e66090d6928f107c75790b081830d2c060493b95c63e3c543493784ea443a496c6bf053d24a68ab91b2924b45548d9492195da44fc573491d83ce46fa48dcf59122705244818516921b3d640a48257048e47f448348d38672234a00bc0171a05016600b8058920f005c88048b3802e22ca2d6c0170b59144600b85109207005c4f7431f802e0c7a09bc017026d23fe00b8b1a8ea3005c3a84701802e1c0209dc01702750dee00b837a859b005c166458f802e163a191c017064523b600b8ef491cb005c82b48e3802e359a46fc0171d75235e00b900491a7005c7b048c9802e431a461c017230122e600b8f20864f005c1934203802e080a456c0171755229e00b8e009127005c56e44f3802e13ca446c0171c2d222600b91b4910b005c7a7487f802e433a43bc01720fd21be00b905a90cb005c7f04861802e3ff242fc0171fd1216e00b8fa890b3005c7d54855802e39b2070c01701c100d600b8034909f005c72d48498fce1f7a422c7a706f200921c5d1570715210e21f8ff290673a0c2eb4831841a48ca39ac6f124c619a2396c2b322fa036a319c017036647fc24991bc8ad314240d991ff0ad2183c1de45f58e5a167a2b4c0170366167c36284930ad20dfc8de45cf8d26167a25ec7f923d9106e00b841b1d5200d2229d0030d8a183c677443f802e173a1d3cccb23f247b21cac0a718ed077615081dc84430eac1fc41838c461b1206cc01719de404c157841a81ab0734370924d05f612f407a8f3880db426c35b406b823a0592013ce9902c9005e0138017075a0e542a58183004e21dc00b86d501b2035436085630d5a01ac432885b0306009c43b80171c8a0ea4146822106220f0c229885e80d7060c00b806d00d6084c137439583061ffc00b406f8afe3812013c01701b20354013806f0305009e013801708fe060c038c6db1d39009e00b818304261b6c01380d9248a15d2021c6db042e0ff2013c027008611fc2fc8855002e036406a806f8ffe22bc2b14043a2de009e0c18027002e0e8c1d48016804f009c021806f00e201ac243841f0be617a421f88a680df009c0218395002e01bc036806b074e0e5c789829f0bf20f0c2f985e9046220d44ce89a50cfa265a1d3c07100d6121c20f85f30bd21cd21cac027008617cc03580710bd217e4243841f0d3e1ae440687750faa17d41ca83a68beb0e9c86b85f50c46450c4d445f5802e39dc0c143a7933a210c4cb4395a1ba159443f40d78b5e38da013c043074e0e544d080d70462009c8a3455ba26e110e09785010a2d009e06c80270e32125c8ff896e872b17cc02140d780860e9c00b80d7072e237c22a83951362429c45c40d781b2035c037806d00d60a7c2fc85f30bd208c44e289a1136226e43e98e630ab6237c4e5865f0886368a2adc01700de01b42ad43a78bf217cc2f483a71341156e78983c31b5e272a1d3c9b1074e2712221c63722461c221d3c0170746060c037806b053e08c400b86db2132272a021cec51f16005c36d80430aea085c1d385390a66213a1d3c9031091010e7c580170db6010c109857307fe0f0c1d3892c87531b6c784424d8a961ffa100c149018d07ee0a48080815f080405781fa844317d48a788ae8433456416241638c5e47b20a1c4b90881031e7fd86930a3103061268ffa802f010c06c80c7002e08841d48143123a0e5427c80c0828721140a18043002e) (ReplayFast.packedGroup 6 0x474c0af455b82de19420afc85d0cc61adc1e3823d1156057c59343c795ee34a461342df8016474c35b880d10261f7440580c112361dd416f857f078e1d14237c55b1d410f1e16f800b0182474c2bf82b90d6e202c3dd877d10261f74237843b02a616dc342853104c60f1c2bf87bd0c86190431f88130f4a20343f385530f8e3c2c151860b0942129472a446f85720b944a0894502be30f2172c62f00d90b7e00580c105be294c12d8a5685bf0b7c005885d0d6a474c35b80c112360ecc11e82e5164508f640687751016434411e8ea085cb474c35b880d0faa275c40986f104b61394335831119020944314813485bf002c0608c3104b630d2060c00b23a61adc40687750d6a0304313833312360ecc32290d102ab08c409ac2df05ca395c8a240c18016474c35b880b0efa398c40986f10f4a20343ba86b501820ecc32290d11d4204bc0228777102a10ec096815302aa04d452c871d09ca1bfc335920308dd04b640587bb101a1dd429785011d5e41bc6c6816702d204940964815986e046461d4777985e29440a9893d19111dae5678ad700de2b6a3a2c9f100de2792379ca6300de29b2340c9ed1a52291a31ac80d0eea202c75791368b073e0411e8dd489c7275c59c44a9990a0c6c55b42dd8afe326c3178777054216d418882dd04be45121c0cb7916ea2ddc0378b5486ef4a5422740818d6a02020a2cf590289036685b80d8866f03dc65042f981ca1daa0c2c0f50309000e07680028403224c7ac820083f73d640fd42f78daa4992017c031005d09a60488cb482830e040a0414d80ca0532130c3770c2d08ce0ea90ba833303cc0cc4029839e00a210ec0f31b1107ce2999284831b0be46784185839e07f2037c6a700dd002e2f4800a82df449c492400b8bc6002a06ac02515c9002e2ef818d04d2138c0058b7916aa1a74036863116f5002e134818d0952035427186bd101616ac34f8f81030a002c47c8a0b047a2e8a005c5ab001608cc1a188170f2a202c3be8e6310261bc4406876102de07cc10e823d808a1df41a191770b0507ce815899e82df28ac49c8c2b19863a5c8f68ccb0c6a07cc0b7881d06e9002e4ec800b152d06167c0869f031a138c35e82b9030a282c0058ba2830b0ae47c0818d09c61af434f880b1cc60614005821d85ee292a005c04510161df41a19177101a1f9c0988153043a0dd4005833722121bdc11e41859856096c61640d58952063413486bd102e1e5440a86f310261bc440687751baa497c1af86830d02138c5bc8b3911a227f446a8cc3030a098453c91ed19960c6c31880d50ddd09864688b390d7a20343f382b916f637748bf9259079a0982271c6bd101a1f544eb44a9831a09a4254891b15a912a635e880d0faa275c13443c5915e2bfa134c5df031a246c32286bd102e1e54405877d10261bc440687750b56354c2548bbd1852266c5bb8a4919061a741a18f8102a63a5c0998e9f06ea0f141e3822504d220743a584e30e8a396411e44a992361ad40c68d530c8a0ecc41a8231095200922bed027188512a609790a50a36409c28b919f126e38c405484a91a951086210857d0b31354e32286bd101a1dd43ea8dd506be2ddc34190d49a83139472c4d3393ae2b12694c6bd101a1dd43ea857b128e435a692c41f1a492b5658f8ac5163a096c56a48939eb2224a502c539140923a618888e89a4f4a348b14d259886435c61f4a058a662812342c1530d0a3a7a691d1c119b509d668c8650845f09d41174d219b562202527d1f7187d160e098821c8497083412542f79492282c8f88a4e843b1df40a98e9f06ea087417b82690e961b8c2c185030d0d096e3188b28849735dc82681be84030524100851904b6092a48fc1b3123d347e5088651175134764dd8fef133d346e6b986449a33059c893850d0a2d08be157822e926f24dc4274d178db63cba68acb550a6e27f2689cafb0a6e27c248ec32f123924de157893683cf079c77c4d11914e109c4614573835e00d2103c2070ae521568bc8bd88497092c42741fb829247640fd85170a1a2152687c69f1e4e461a686c6990d95191e1e4888082bf0f24594881f0c8e397440b87951652132474a91a5039e057a685c21306c9341e08e8f729a0b10a44534cd988523362681c8af182533fe19783a899fb139c76c4cdd8c5239da66dc255048a00d2595c84f165533662c2842f17d515ce2ab857287bb0e641ee8161070d04de2c58136999f1b5c09f820d0a3615d48a6923099830ccc38c4997932e3f9a657c3d7225132ae02b81c49953142434a4beb909e237a026c04d0a312eae1ef83e101c12cae09b8516832f080c09e81969637496c28b4adda0660faa565c53917a92a2690d8c24939707bc07049c5884e00d24e0c1870a2d265e7fa911692770e4c7584921885a401a489c147114d12462aa8543204212342488fc68723455c1c84089811204fc8f244f187863f9a1b3c3d7072e419a17ec2a124b109362a582fc8103020448984f106ce0934547919715d509361b384f10102244c0c6824d12750e8e6668a84849b084c36d8699049a15d41e184df134a0c44926408189e2265c406880b12261a640c683a316962fac3ea8080874713c44cb88130de220343f38913031a24841d18be9137b1a647df49a1893e488a1d1c18d09e2244c4cb83e510261bc44d089bd0745))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c35c880d0eea0d0c7508171025e409c60840d581aa27841a1869f14121e9c50886b910261bc40b78a150c6242e42f98a0282df05c450540d5801614e429b86b507661a7c0d6903f04a2177c85680d50d72057c409842b0fba05bc5ca41ad8d3e06b41a18ace835b2e8c0b8c6b9101a15ec83990a91009058e2848ccd23fe15548d14135828e04e446b412d8c6245fc6ee90f51dde199a06ac3b30bf20ccc3138134804b22bc4fd400b804a17cc06a812d16ee002c5be80250d6a058c1d985f9170a195c5c486371c6d058e81a91c8825b246c35a83b301aa009400591d30d6e20342fc812d0d6e204c378880d0fce2dd45bc81578c5e432c2508666825b1f5486b841f0a2a22bc285849b094a38c206ac0250be6009400591d30d6e204c378880d0fce1f5435a891b1a320ecc6c885f901aa283c68f815704ea28340968a0a82af2e945d1812d8afe252a06acd190d6a246c1d991d30d6e202c3be880d0eea1f5406a8d191b2204b413a8157083e11d486b8e2d148e27ac293857f226d055e28d8151915e04bc75089e6825b04b420f848321ae339c5158af502e23a82096c51b115e04bc7508af081ab1914750812f0a361ddc20f84830aca0a5c52440c1909e0abc88740258016474c35b88130de21f7435a80c101aa2ccc5a38b49004a07ec1d9812d14e2058c2f68b4a825b09442f682dd169500965a28081004a1e9c5a140d58182002c8e986b710261f7448d812d01aa05440ab8b3500de17b459e41578016030448d812d01aa05442f680c1025a03542bf800b23a61adc40987dd0d6a1bc448d83b302a206b40fa843b0b6e1ef432181c7101a1dd411282670e9e1e1c764864100de29f446d8157040107d653981630bda2d6a0e3cabf00de17b456441ada3a609442f682dd11ba2d6c0af843b02af41bc71641518d6a0ecc0ab81ad02a229bc7c78b3882a315fc8e986b710261f740fa843b0b6e019c3d2880d0eea1ef43208643044a099c3a7874d1d921e1c01288d513fa29e4100841f20de395423680f11e0a071c0a881691b1908063de843b0d6e202c3dd880d0eea3abc295852f21ee3d2418c86ee83eb2d547c78a72835b009456241578d6a0ecc8e986b710261f7440687d5035a198c10081f502ae138a0fac41f20de435c1b48b5482af0ae42bf880b0f76204c3ee880d0eea3abc4028347068a08f421d87bd0a5616dc297864303b2099c3a7874d1d1a1e1c3b681571e921bbc87581f5064108f63ea89d716a908063ea8d32835b275c1c040d5825a030400591d30d6e204c37887a516762d6406a81ad14f608042f68b84840347b431b8b88835b23640af85ed083e379c5c240d5a3a6035435b412d8182002c8e986b7101a1f540968b7d23a61adc40986f10bda2dfc85c86311705057e3148251042a33148e88589122504b65be89d716e9035640687d51d0e2dda060c00b23a61adc060812d123603545668b97172a3754694857f025e2e4c31a842f0b922e3a06ac00b018204b448d91d30d6e057c0d680d50bda15fc40986f1101a1dd4405846f14c2058c57540d590161df406a8025078e0d0c5fc8a1b07923a7a0d6d1d30d6e202c3be8bcf143e19140a981ac82bf08f45fd412d8182002c8e986b7101604b416f891b05ca057c16f857f23a6452c56c857f23a61adc40591370a02343a0afc57f159e00946ea8635174604bc21785c9173d04b609685ed1236057c100857f0182002c8e986b7101620343ba85310f7a11bc40987dd00de346a298c57f23a61adc409880d0eea202c23786f10fba2bec0b186f2825b1ad448d83b302be08042bf80c10016474c35b83c708761ef431f80250afe20343ba8b1f1d4218d409791f3025a06cc0a98a34878f15fc4068775004a2bd47508635025e47cc0d98c108403057c060800b23a6246c10085ed10ba1adc40986f110160f1c298858314a635044ed453190261bc45918d4114d10f1e40986f11532350461842018d6e202c1e3802510ba291c2c18b1882bf030400591d30d6e1ad448d83b30c8a3754012812f02be08042f68a491852054c21d812c8403204c37885fd23b2113c1008369887638b2100ca9b1a8230da0afcc7d0bda12a41b48c848183002c8e986b710261f7435a80c102be2e5c5ca8b8d1406246c1d9816f0c4e156a0b7c0811732094416e415f8182002c8e986b710161ad429882010c4e246c0af83b30afe407c342816f13c6194456f420190161df440987dd23a61ad4040825104020ecc11e82dd14422f445758153127a302a11ec85d15ce287411e8bcc8a631df45e78a1f02a6246c32281ad927a301a060c00b23a61adc40687d50d6a030416f891b076606b431385ed0a6215fc340914b0ab618fc50a468193ae2e8a298d1d30d6e202c172c85d0d022b5a0d6c6b50016474c35b80c105be246c1d9880b0f76204c3ee876b06861c7421c850105ca01bc21d8a11176a054c298854b0a8606b40da8e8302ca3632172c2e517511c7600591d30d6e204c3ee80c105be246c3b5880b10ba1a06506858317490b7e8e986b710161eec5078ba7177e10ec29785310a02152c5d98543035a06d474181651b41030600591d30d6e20343ea86b50182246c1d982df0c4e17b40af857f0d0a1a043de863f13ea156e80f855a8d0b20343ba846f10151a064eb8af482bf17b434085ed0572) (ReplayFast.packedGroup 6 0x4a0c44688a70ac309cc2b0439987320fe40c58f12915714cc612445f9c5a38cc673845f17ad224e7ce819e8b130a8464d427184e2162400588518c521b148568135085210bc45382af0c05213620e825b042909c62c4827106c914ae15a88a6876706bc8f9427184e218a44498b8704e309c400587ff00e2133c4268c1d0ac509c63108e770b0e021442685ed12361ad42ef82710a56037c066833f01aa0ecc496484d90a2213400548939cee002a428c6212506021419ace77036615240e18017066a23fa09ac215026a3312426c365042606cc0e0837f015601c2419cd6915dd20762728ae28d671b6c2b883f903de158a13dc4ab0ccd09c631085871cae09ec13880128b1317b404285df0d6a1acc3108587250610a421788890b1120566488bd10a6e28823e3c1910a2d0986159826083ff0bb41f381fe8eef0ac46478f9b0ca612523b6caf30a662b8a2c4c6951952162429582b501be004a221c0a70152259c221476b82ca40e4137451185620982213c8d70a21052616889a48277163441940c79eb20524063842d084e04ec01a4757884606b23a7cc210a6e29022e4c5c914b91d16216902c83a7185c30c8593092900ee01d81d2870f0e1c1dd43238646185a221c443013610fc4d880348e1336bc76b87088e531a648ef471d84be15e42da430989ba0c22379c63723d91a169098bac8d031d5c334465f883e450a32bc33501c1194626e85628c8f48bc2b581c48c87296c52e863114bd03462ca80d08c8342d428b46358876184629a8e2c8c1b38a470a46018b121462068c43f01a2026c22145c994aa18dc52f45498366143c2498548847f037c79a423b8af216cc4d7859a800b08ec002823e8b07032c066865e81a3195c21f86110c1a03442c145b789ca2fb22c7ca5d14aa495c52645898d1e40c442745838b26110c742865e8afb183c1df455b87ee0702298c4cf09f114ae87e830889c736a482f8cb2894342041eb8387a2ae0e1a1b6c36d09c50e062508cc685eb0e0457442e185ea0b821c0d1b7070105e66fc81791b01149e0408a2289c738b467a8ce6894337cc22f8df68027004c30b449b888639f400985931d09110e30b8619013a10fa15fcddb1a7e0afc6f442f592860bd2185c30b07f5101e2678570878f18c42dc42e38e520b8c7138ce48703290c29a8c2286db0db4672845d19c10db62308cc886d318c43178c3486431a8c89542f597fa302a172c4f51c650b8e89c845719bd0b864988c0685bf2444428853310990b768a986b885773df405589990add0a5e2bf863f22b6147c2d9416f827e05ba13ac6990c620aea12dc509049705442078548847b41542c788de804b08c4164400b801603540124171846220d2012c025001604fc8138b5c804b05c4012800b027e15f2112c09b012e0b8a100c6270136025c94482e0835b3fbc9118fe505ea479a012c1ad00160354012820106ca1ad431486dd0d8908062f68025804a002c112823d04021a7c35c88130de204fc12582dd0a36020420f853320e630ac54b91ed0c6230b2100c69f040108f614b82df044a002c11e869f004a1ae440986f1101a1dd43b082e504b60c8413a8b1e8643083409f81c5156a027c8f6831b0c020b1a172c00b23ee313a16fc23d00160b7609f824b02dd0a5e005869f06da39a211ec00b149e04fc11e42759d42110c85842258d3e089211ec69f1a5239a467c8afe844b002c66782018d7220343ea91f71a4a46520fac631217106b6751800a8277091c09d415d8af605742cc4025804a05c606a800a82df08340e280a921b63a9a06ac20d027e06fc826926c804b1a7c00580d51742009471740d58016035409f8bad23b206cc0a8c50920e220e206ac69f0d6e20343ea800b01aa2e444eb8bba81ab403c012d195083e47dc3ea90d707da2eba005c00b004a03544ff853716b1035601280d50d3e1ae4406877512361914750812f204e28da06ac00b0a7214dc012869f0d6a2f3c68c86b9101a1dd448d83b30c8a3a84097851b09060a5a012c0d5001605bc0a889f90a6627dc215802482df054406a89f90d3a27f4839841f0049054600580d50a6e14e40a88b3f085622bc5a841518016246c06a85371a2a2afc5a89027115e04bc20f8dd681ab05bc06a869f001607ec35c880d0eea05440d68ea1025e409c0b841ad93ca14cc4f14171942e14cc513415183f6408c215815082df035448d869f0d7220343ba816f13d63a840979027146905be34f817103e9035600580d50a6e14e40b781ad0d3e1ae440b8795101a1dd41008a8312362b7c2f68ea117a205f46654201801614dc0b7869f0d7220343ba9023085604bc4578ea112362bc20d6c16f001614e429b8b8d085622bc5cf416f923605ba0b8c69f0d7220343ba8ea11e2e202c3be834322ee080206ac91b01aa05c40d64201808a1ae440687e70af63fbc8398235100a04542038f87008d06b634f86b910161df4731880d0eea1f540d681f513d617b44f8864713e907d683981c7883e22bc4f341ad868643447508231025e429428b851b204e107c86b8a35085e213c34980c1055e097c72883b882e3002c34f86b9101a1dd40b781710042058c0d685390a6e2f1a0d6c42b204614540a3868f1186092410a41718a7214dc5e4902322f647120b7c00b0a6e1a7c0b78af520e6107c4578af082df)) (q (ReplayFast.packedGroup 6 0xd4420982e317ad0886494902709ea28cc15b822117ad04de1cb84a109de17cc13c84ef04fe13bc1cb81370be20e5c17a8caf05060b9209bccdd0bda04da13fc27f018117362e681928107020c12b82730c670e3428b44ef872e128435982730c6613ba366d26b13b91ace13984ef072e42041eb838b0d1606bc28c892113890e36345838c8cff3e3c58b4633828e344230ecdf3098a37ea277cead06ce32bc2fe404d81161afc026422d8a9617d2110c4e5188906c6595884f0361065e357867e826f04dc11641618c4239da09bc2171a2e20440b085550a1204dc0cb8fff0d12224c110422d9cee1884116408584620212214c8490c0d04de28488af163610a4446813687170d441c583ba893746c424d442f8d6210ba09ad1f7026910fe2bd863121990e562bd863120d10c8e1a883330c4e31dc7f8901d0566029c1f0831f06450cc61a88ff1203a0f7c18f84ef06620e5218fc593035e10fc18f80a90659100636184008beb438436645b7828e070c28c458b828e1d122b0c6af071b1a3c349838c8a230f2c76d449d89ca1682238c3511fe10f767889142850716dc63d4161842e1b6c2b88d17099e085c359856307ba0584141442fa1fe0474873442d8d323f7a1c3c3510ac108f61a8823c86eb387432243598c4646548fb8ea7085a1a3c288884e864f499c30d865321f5093e4b3813a80bf02a41278083085a051c02f4135a32a04fc216813486130c2430a424392360222107c1b5064d053e44c88ac825b0eac4554089841e04b40a7839901122a220a7c20f025a090c58b86bd101a1dd43ea899516e6053c34f835918f1053e31180cf0566053c1188899115a24442cd412d9e5620343ea880b0d32090c217820f025a0dd42488f2b1016398c40687d5070e23fc044874e86eb398c5b88b1306860e1c0ae8c74825b10bc1078243025a1274795880b1cc620343ea8491070e2dbc1a1837519aa152c6668c4286eb165c2488f2b101a1f544058e63070e26044c28b6f0efa1a6415c83e507860f441e78471010202245208c2102a6310c1ba81b3199a17d490e825f077a10742a58fb10fe21a342eb8e3d18d911c679588130de21e9434c842509ca42e492684710c763cf21c3c32f25160e1a24ecf2b1016398c40687750faa1a644c58387093a31d21c3c623019e0acc1c3814e893b2dc41acc57b128e41ca0a7c32f019e0acc63b8ff10e5a093c12083bd06b2238c0dd8906825b083c2178f2b1016398c40986f1101a1f5434c8243065e0ae41f288a51626227c451812d0c8a188c0a782b318ee08c4127824120ea166c20f849d120e0f0c8c744919e56204c378880d0fce26f21c3c231078612742cd4243841e124412183c3041e33542a58ccd070d13ae0d9901306fe005a248c58b162d090e107836504860e1e57f8f8f153d090e0d98633028e070c816420f84860cbc3ff8071134a0f6410783db1ea5083e0d9820f0921090e217859712de428410986db070e1b142b8857d00e2266427582430a610e1e217838721421b6c4d283db0d8a1874066857d0ac61ffa2bed027036615248ff8147111215f230ec9a507b20f6c850842f0d6a22b429883b700e2134447682870c391246284849084b7096c28a442f885e0cec4d290a107b60f643ff885f00e124462bb8c92921b08c446848df8566349a46ed0d114c12366316883691a33fc47598718902b0f0c18886ee835b0d1c0d647ab921a1c623bbc23901e627ba32bc3511951164640688130fce1bc465f458b9f1e2aca2c2c579234115a631b87bc832f0ce419580e109f2065a117c5691999081e2c8822e832f1b6c10340198032065a20dc0f5139108be1ab822e864f42dc20d40cf8c461c6419680cf012e02a419388ad19261a4421f81af2039124685084910cad135e06d8c930929052636d86c507ae0524820432785661cb41de913509ae0c9a277c62305663fcc94689670025053e38c831105663cac40986f10d322c4c370814f0c6e2c3a254c631197d10be36c812a832b04fc38087ab1ece065490342cb8b0a36f421481570eee336214bc5df018109c684f8509115e08a466c4157a13e142446f4135841a2362060c0c1053e09c4468813506c903062f98271053e030409ac351004204d42178429114e162c1579226818309c446885ed01820a7c1a986b91026202c3ee86f11cc60a5c1a986b910261bc43ee880d0fce0d4491a82cb095231840ab8c5a89531ae44058e6310261bc425483c307720a8427786311642426c5ed44ef97ba3dbc85c439186a20e441dd44a99102368c3c18bc509521bba165cc6517be305c62b912b18b90a5e1a984ef102a0b2c14b82e123d9030610691f7027e3a9c28d842f038a025c15d825704e6030246cc2bb038914e609e8caa89df14e4502853311b9101e2038574852f13bc46c8b8d172e0a5c5ca41378d2a04dc28b48ff9de62fa246cc53311b123765168d4113a523665d48ebd1749235e46b85370a66289246bcacb146122ae1058400853f17cc14f438780e20e1c3ff42838506067a1ccc8ab17dd0a7e14f832f073223441b243998bda0a7c468827107323374428c397045914c6109903a8733204468b8387821614c2116c35107ae41041168386853f214413888d111ae0d441eb9041045a0e1c1cc829e91af0e5c13848d184e2161c0428429085e) (ReplayFast.packedGroup 6 0x299a00cc019065e01fa00cc01907560cec19c807308aa0db426780af051a2be2039c3ab06720cec03984cf015e0a3427d40af90b242841a94073815e01cc10583ab053632e2057c073075602bc14d8ce10033425c00c40af80e60fdc1d5833906560cec1fe80af053633ac2d78285198d02be0c6816d07ca49043cf8741015d0ff610583fd10b6025c22643fda05e137410583fd0cba1b0c7d289671f4e07a42ad837f059d006610583ab065e0ce419584d90032234a0c6c07307ee0eac1978ce300ff3d9c81e407382da0eac105848f00fe1bfc3a083e5015e0eac10583f71b960eac10580730952128c0c684eb09ba234c04b8d3689d7082c1d58dd0831b0eac1058073091e12a4251818d1b9234dc26c809711a5063610583ab031a0a146dd44a98756082c6e644a18e624172039c07304160eac19783390656037400cc1ef03d207b41fe80191dd2156a247c0ed01e237321fbc20b07560cbc19c809d09aa234c0f781e907fa3ee42ad435381a613ea166c11304650ad616688ed0ad900b61a883d7239e0e5c0168043026d00b693b8caf056a0e5c1b383d707ee0ff41fc86c30622123c1a986b910261bc4142802d0c2a18b43348c44891f3ab493b8c4687ef082c1a891cf026d0ad61a891cf07ae13ac84081ab035e0d448e784a920820e5c15a83d707ee234c2478035050a12848ce8539027a1462275cd99026d12a6820860f0d890dce0a3884e82ab055484c4265981612a4604891b06e60994040437386e62e6448d8aeb09523024795880d0eea13ac11890d1169649dc5ef44eb89520a5c604437386e60f0c1e48b4b1fce2f7a1b9c37309523024493878319aa1dbc2a581f10bc2300c2758bde8bc3177c5fe456182a63a7c4c887810a961e4456e44a98be20dce8bc8bde85cb18841b2426595d609945fa8c0b232e2a3c493833084cb302c34c86b9101a1f9c3ba87d517ea2bac8cb8923180615ec83990a3083e08e42118eaf094a06b44024263a0ee2ffa00ac0150bc1046e2b18f16802b046c5c680151796189408d8b8d002a2f2c131826505ca0d941b8c6d50c421b12172c11b171a084c36a8bc70366070481d80fd155d099608d8b8d04c61b5400a903f1795098e5e88bd517a612a45e686370f060f0c7e8811b171a1b8418889a51791046e08d8bd48477094414b411b802a2f2c2548bcd023618dc11d411b82360ca459f826317a209945e980150be22f2a132c35109522f34795878310260f0c37891ed15060ee423882a119362f3a131c0150bda2f2a11dc5ed17a1046e11884a9002a2f2c2f880c117a500561728bcf002a2a0c11b811b217a2cfa08dc3510c9900561728bcf002a2e342b08bcf167e10bc5e982f707860d0c15c84a9179a2f5431f8fd10af2243c48586cb1b8a3b1c4118825100a1e04205837306e2046c131826505461d6478186e5126a08e411d401585ca2f3c2548bcd17aa18fc7e88579121e242c2b08b3f07920d0c1948e411d8e08d411c88230eea20147508115081600522b0c4a917aa3f445e683510ac22f4c8dd86b88ac312a45ea8fd1179a15e42fb86af073e2f4439a8823104e1f543f386f1133a158486b473586a218fc440904907861fa43d687d724fd19365ea84a9179a15e46bf8bd30bee1abc1cf870917a10b962548bd51fa22f342bc864d17a6465c54182e51cd63302326c5f705cb2f543268b8d09522f345e88637097a2a0c39a831105ca19a423887f70786378225ec4db09791cd62548bcd17aa18dc38c8231065236bc59f86b3878611c2326cbd509522f343268bd30daa0eb42968bd1213208c411b8a830a0e0b9438c464d97aa0d6c04491970a0e2a0a254c5e70951178648d8ade8953177c5ea85e1095218b45e9808104f21ac43c183c306a21d241c845e18bbe2f545e584a90c5a19345e785e117a61a6421787830d720f0c40687e7241217361509036895312a42f18bd08953179c5e9891b15be12a454185df1f1e2f2a2b1c231052d12a625486230bbe198c2f38bd3095202043588279027512a62f38bd30952158c2ef8bca8ac72f3c2bd8d7f17a912a62f38bd3179e08c414b8bcb0af62f5434c8f2b101a204c83987e70de2178c25445618c4e12a62548bd088bf1a94690837088a31ae4795869b1801092612c824900690bae175819283d707ac035423d9f5e08f2217c243001504ae368812a84bb089c48d825c87bb0f747124383a396158a06dd01d0d22036a192c62f0e690b961598623064a0cbc00986911a4d071609f820d03890b6e6e987da856f3c1c16d8e788517170483d428381d22c1213fc03d00f21fac0768dbe84d732946af826b0f4205f4653426b9abe25f464e422188a2113c0668c9681af08841c680d704fe145a06bc26f236e1ad41108df901ae0dac882829b052a352c7098ddf05d6173206bc5fd071a37e428a906f04d638b422f867101ae310213fc351085d09be110826f04fe311c1c6826a84ff0884357813906a2439a137c26f0ac2145a110c221236e0a2c13c8273026e0a0c0a38139118641bc8bc827e8507409c28d851720de143413fc45f1466466c3b5426fa04e311a110c2210bee45e46234221826e0a2c1108273028e213c1358273026e09e42fe828b044204e40a380350d5e28cc13f88c30d5e104c1c1826e84ff09cc09c8147006a13d413c820908a2))) (q (q (ReplayFast.packedGroup 6 0x36cc8b68df480f703ec6dd80fd1bd603e466380591bee37cc25c806902b6038c06680cb007a3f5403c85ab0e061bf43da807b0cc619946fe8f9f0cb637bc0e6818f093e37a43098df480f701646fb84b902b6038c2744007800e01ac69f40298052041c6f58101198e023c03480591bee12ec0ad80e3019a0324256807b1be237a420782e9092e17fc0bd87591e161d7437e870d21ee1ff40ea8d8102da36cc091816482f70af41748069054a413c10d8ddb11c6109c14181d503b236cc0918d8080f712b428e840f1be101ae02c803b895e37da014cdfd007637ac0818cc7020e36ec034815b00b237dc064802900f620243d986fd0ffa05b4035817480f700ec6f581071b76073c0818cc700b237dc25d86390c7a01ec3e4855280f7056c0648f030dfa254c3fe8d8102da01ae0bd806a8053331c01b8dbb011e01646fb815b00521be41ec403b811e01a402c8df70976056c07182ef0cca0cdc20d87b30f6236ec37e879716a604040ec8db3198e36043fe816d22ad001e03d8df300d237ec0ad80591bee03f407d8deb1b76001c6fa8095007637f41778665083500ee6fa80591bee37ec24f8df11bea102407d8dbb039e03f46f5806900b237dc25d815b01c600ec6f48b051e061104082c51f1bf100ee02b8df501f2331c02c8df7020a00ec16985a504b900ee663803b1bb5041602c8df70976056c07186f90e061e643da8f4b09d216ac3318582800f03ec6dd81cf01fa37ac03480591bee12ec0ad80e3000e1be438186fd0f321ed458281a1066e37a4201851d1bf9001e07d8dbb039e03f46f5806900b237dc25d815b01c6041427483370cc637f40d48de9160a001c78181a08353147464a85bf2119001e07d8dbb01f2331c0ad800707b106860ad80591bee03f46f583371bfa12ec07184e90cc603e466387e10b56160a082c0fb1b7603e4663806900b237dc25d815b01c61ecc3d88f03020a06845a9816d02ea455c6d9410581fa37ac07c8cc700b237dc06682ef05d237f46f48613092e100c3f085ab035101ee1c2822b1bea105403d8d3f01fa041203dcdfb070a08ac6fa841500f6331c08181059bd60bbc17481051bf901ee02c8df7097601ec6f5810707f901ee0ad807b0f66109e37e87f287fb36ec1fe86ff0e82104e4798df887fb36ec01b815b07b320bc6fc43b5819a103423b844a845701646fb84a3093e34fc6f880fd1bd60bbc115438580b237dc6fd84bb00ca34fc07c80fd01f637ac03d8cc71b7601646fb815b01c6042c0d0c0630f661ec437e8029000201e203dc15b00b237dc07184e9066e198c0d08dfc80cb01646fb8dfb0976038c047807b1b0201940ec87150f961544043c5211bf101ee02c8df702b6038c06680cb018a021c6dd810125b6331c6f5803700f61c0c25687b51be20cdc115c0611bf907de02c84a31bed021e04780591bee37ec0fb8029010e128c6fa408780c6331c0438e8283ef056c02c8df701c61be425684a31be237d47418df908ee331c01b880282b701646fb80cd08aa37e4231845d1be2056c6f941999cf637d2082c51d1bd1016607f81051a7e331c0cc80591f69042623384611be201846f9405980b237f407f81091b7607dc0e781cd1bf611346f741f7820a331c6fc86ff0e8204246958dba834317042c14199820a331c0848dbb021706046fc40599bf201646f8810b1bd60bbc0828cc700c603fc69f8037011e04246dd80e308ce20bc37c81991bf613240e787968333038c085810501fe34fc0848dbb00b237c4663803708ce20bc37f87410df61c1c37e818100c637ac06681991b66072425382f903ee35246fa8de907ce131c29e8def1be60ed420a84791031066637d87070df2042c6f58105198e018c07f8d3f011e04246dd81a1033237bc17c83b71bd1068626384c31be643c46fa4059821637ac1778105198e018c07f8d3f006e023c0848dbb01c6490c6f984c71bf2118441786f90df606643cb87071bde07240e58db31b0201647b68dda80b3041408480590342455a02cc123020a042406480c5194605041c288e5082608ac02c406b80d635aa12cc6a9079218dc88d404383660acc021422d83660d445c383bf005e1074157842704b2070c10a419586364582021cce919dd004e638848f008631641e1801317823f9c5c083c91919010e62c835b00861e9c36b90af18fe4894646819508ca2092021c0131782322c0218ab906360fa43c68e63191a065662c822d1999010e0098c590366409c66691ff186604bc2a58ce9191a12244d98c870ba217d486688230d064452009c1951ac631c41fe8195002631fc3148e7718e1004e1ec8195136a010c31182b300261a4418f83be8087322c646804317021a941e1891b164a0d0c64385d10af6220441187e7100a488c28084890b3e3162227c881104e1bc46e2920d0d020f1a0cac48f00862e041a18c71032a2954254812f06be1dcc3be8c3300862e041a18e9f07860ff61fe844e8953409c62c4137872e26aa021c39707ae26d409b804318e1123e48d8b24889f084c4d281c101fa0dfc7e443fd836631620a2c8df1fe20c3c0a243f79ce249c400e914121e6409a1a9c0ed1db10cae1069104850b246c32242219ce6066c0c6c13f1ce502be02582d91cf101fe26789ca80631154110906f089e4464018816709c501ce5698b130636) (ReplayFast.packedGroup 6 0x6ec6d981c901ea07e439f86fd0fd6331c781803d009e37cc01f8446807b00ac4574017805637c401b8d3f037a36ec0dd8db30392000c0008017198e00f407681f90e7e1bf403c8455218619e483c4017806e34fc02980170002016c266847b1dd21e9c27c405b9be600ac6f884051bf2116401b8d3f037a36ec0dd8db30392014c00b800300023ba43d3805b05b239e41ea8dfa80b7000c0008deb01e607e439f8f030f9a37ec267848509f100ae01b8d3f037a36ec0dd8db30392014c00b80010056020c02d818d198d016e6f9800301da07e439f87410dfa016c6ed924b00bb11846fc405ba45e0b5c16982b71bd637a430e8856805700dc69f81bd1b7606ec6d981c9000637dc07a81f90e7e1bf4015805b198e0e0479d405b9bee00ac6f984b9006e34fc0de8dbb002e000c07a8df90ade11740438d810312341a015c0371a7e014c000802b00f6331a015c0371a7e06f46dd81bb1b6607240018df701ea07e439f86fd1e7600ac6fb4037896237c402e8cc700d636ec02d8df70056039400187fd006e1bfc6fd874107dd016e05d8db300d636ec02e8cc7096237c402d8df9013203940018001010637cc23087fd0df61bfc383874103f223cc0e68dfb1bde133c3a888591bd20be46f5408388e6133404140bb80d6027c0d181c0810713e42ae85d90e2101ae02e8017036e36cc03581871b0101ae00181d100d6159c6fd8df90f0a1c8c3998fb280d712846fb8cc700061be401587fc80bb12c46f88017000201746dd820d0d7d01760358df7002e12c46f8805d000237e400180831be6117425c80871b02062435f40878396112429180110e75020e02d807b88ee04fc045406b896206346f840659bfa0bbc6f5405d81d6039c6fb8dbb041a39ca020c2e701c100463cc8721088200440ac403780061ff437f874109461e240bd4017800600dc6fb8df9002e010409f8a1880b314847cc8dfa809b127c6fa40418002118c2348df1198e144c09f804c802f37e401b8df7008237c4457804f1be6121c00b803f8a4600fc0c48d80809f127c0cc4017808237c422a8df9006e37dc001804f1be611f466380170fd5013e0208df108aa37e401b8df700060f0422340419bf2000c28984751be63a9c01f8a28802f005c37f403f8a3e148c6fd8d071b0100de09f8037115e000c519403788fe00a633c84f4800f118429192750ff9000e0038dbb0006331c6fc817902fe061c6b54003800637dc0b680291ad612148f74029800637dc0b68e730e3d000e01480071b7606f46b580030052001c6dd81bd1ad600dc6c081731bf100de014816d220a001c6dd81df037a025c0418168805300dc0148df102da00040bc86bf198d00de0b680071b76077c0b4838d1381000e0018cc6805711a46fc4029895a34fa003c06b000e35ac0be8df8800f05b40858cc700021afc08e816d03d6494c0b3400382fe37e2000c0371b7600ac69f80031bf6000405e806503ee37cc0148df4800301646fb815b000637ec25d802b1a7e00dc6dd8101198e041c6f580410002154401f8d81028237bc17680068083109c3e4403780b237dc0018dfb0976000407181cf006e37bc0a08d81007e15443e5874303f205dc6fc403f8006021c6fd4037800637ec02c8df7005634fc01b818507ce37ac0818413198d00de0018dfb039e01646fb808f0976056c071873b0e861f143da855310121b1c33184a31bfa41446fa861305e601943cb80691be500ae02c8df7000637ec00080e301f203f407d8cc71bd636ec0318037028237bc1fc83e705da061439d802b0ade23d201bc0fb1b7603e40718d8102ea112439f86fd006d000e4cc88af1bf2000c66380f91a7e01646fb8041009e00fa020c0591bee02ec03d8dbb000201040018cc701f234fc0818deb0e7a0174027c4a3081e37d2020c1cd039637bc0a08d80807f03e469f80010d1a1a4c0628041007e376c6b5811f009d02ee03d8dbb00021a4434680c902da05dc0138d80800701ec6dd80591bee033405d8d811bf2000c08b8df28007148c00140bb80020324092835102d501ee00086910d1a03240808cc700f602ec6f880c5019a032c43b8deb0192219469f8101198e056c02c8df7094637d420787f500bb000406282c11bb6017444440bb819a032c0648865031d01ee0b6802702f101ae6fc81771b0100de663815b1e75005e3db853a800f331c01b808f02b6038c4c640019bf2043c663806b1a7e03ec6dd818100b237dc07e8deb00c6056c07181a11be612e40038dfd05de199419b8f430f62000401c87971ad607240dd8db2800f01ac69f8df9021e331c07d8dbb0302056c79d80591bee06846f984b900d634fc03d8df100ae37e40878cc701f636ec0c080fd1bd6001c07186ff0e061d043da883d0cc6005c05d8dee802f033406289991e9a44942dd853f002d068603d8df1019a045e2068475089501ee6fc810f198e01ac69f80fb1b76060402c8df701fa37ac003815b00f609fc38187b5066e127c6fe8df5082a17047de410f80b237dc07c8d3f021e12b46f8410f821e0ed46f9410f81f234fc04781011b76040c6f58df9000e01646fb80e3034237c42518df5081e008c6d981c9035206940d38d6b021e045c6c081891ee506a625c80690e721cdc39887b501861cec466831703f9068607c818f9a7e01642568df682f7)) (q (ReplayFast.packedGroup 6 0xac6dd80171ad6000c0dc8db303a201046f58029198e00e40778df908c2148c03c80110df100a6240832b0051010602b82d91f8619dc2b584f523aa12040ce403d803e37d40158dbb094634fc0dc8db303a2005c6b581111e6e074400b8d6b1be6000c47d91488057000c01581cf007a37dc07a81f90e7e010401e803b1a7e016c6f880570096103421885df20dd010601e8df71be6010422e8df88083007c6fa84091e0600f46fb80410285013600f804c809700f46fb801f1bea012c0318df308aa00ac0e780171ad611dc6fc8037198d018e22a803d005637dc0e7801f1bea000c2048df90a3e050c3cf87412459016e00f8df5007a015624f8df680a70a040554041820a00aa01ec03d009d00fe33d867100c900f601e8d81002e35ac015803f1aa21c9439f8003008202c42244041805600f46c0803f002e35ac088801f1bea13040e781f1012a000c3ce80ed0442331a01fc52900a900f601e8cc7007e36cc04c81e51bf203b4031801f1bea00ac26081cf012a000c00080bb00820d4a01fccc7002e2c446b5403d803e37d401584c1002e35ac6fc803f007a0b346d9403d81320154015801f1bea13040e780950006000403482950536376c6f580f3007a3b646f782ef1f0637f201fc51f00a900de01c882f1e3a34aa015c01f1bea37ec01584bf096e37cc6fb8037122e37c201bcdfb003e37d401584bf1be6130c6fe80371bf2005c6b5803f198e00e441786ff0e8202fc25a8001094e34fc1f980971b6607a402d80e0807f37ec00f8df5005612fc6f984b7013a37da01bc455051500ae6fd8037007e00ac6fb403f80f637f46fc80370212331c0418455007e37bc0e68dfb03e2007c6fa8095002e00040358df11ce6066c0f68fcb116637cc6f482f300d21c4c3b882950536376c64c8dea806f01ec6fe803f1bde07346fc8dfb003e37d404a80171ad600040298cc7007203b4417807f0dfe0bcc3a080371165014e03d8dfd007e37bc041807700a60bb405e40779bf6007c6fa80691be6028c6fb80770095028e0348df3013b005c48b847b22063e5a041cdfb09ba03d407380f31bee34fc6f58673015e423a029c03f1bde073400f8df5012a1e5c39d800300a602f203fc063010501ee03d8d3f0076039c0358df1007e37bc17d81cd1bf6007c6fa80950006245c6f980691db101ee0358df11bf6000403d8455005637dc267807f245d01ee01f8def05f607346fc801f1bea025400b8d6b00f6331c031803901da020e75f882e80f701ac6f8803f1bde0bec6fd800100ee37cc034807b1bee133c917848100ff0a0473c84f680f7073400f8df5012a000c07a8ed880ef11dc7e5406b802e33ea01fc03f009f005c28d403f9bf600fc0278cc7090207bc00084cf10de37a414a829b1bb637ac03592b31bf901ae079801f1bea00047988f14809f00fc6fc804f08c201569218df2809f03b400b8d6b007237ec0f78001007e133c4378de91bf220bc37d8707009e34fc05182f9057e0a3c6f5404f8df21d540f78001099e21bc6f4801f012e48bc42d807f0572430417382a6807f37e46fd801f1bea005c6b58003000237dc01d8d3f012e216c6fe803f198e00e424f8469105e3d0c6f886f90cca015c3aa8deb1dd20b3c02a82b91bd2376c10f872a807f37dc00f8df5007e012e24f8df0807f120c14d81f1007634fc6fd8df70056000404b885b1bfa007c6f5866504ca0e3c8ff8558805737e422a846308ba37c47e58df2803f005c03d804b1bf637e46f9851f009e005c6b5801f1b66044c001803f1be233b46fb80830055013e0258dfb003e36cc0658d3f1bf2122403b8df7018a013c6f9404b8a7a008e00b8516803f007c6fb8df9004637ec26a854121fa37c400b8d6b0006012c6c08111008e1c5c3cc897900d5012e0118dfb03d213540658d3f013a005c00081230372012c6ae86611756387a025c0cb1a7e012c0118dfb0a82048c26a81e9013a3d9c77586511085008e00f8df7019634fc6fc8489002e35ac0018077037236ec0e7802301ea07e439f87250f7e1f946c081e50246020c064809d00020384059849680ef331c0788076803f007c00b9026816717fc173804b1ece00d415c82ad0436323c6f482a51a76016a011c0030806103c20a8df11be6116428f80b2803f00040658d3f003e37ec2658df9000643f473d84951be237cc201845907a9007e2a081e900461bac00f85931dd2188c7f98e791e3d033600081df0316022c00d81648197005c01d8ced0a3503160008479082a134c93984f7227a407a05ec29b1bd501de6fc8df5002e35ac6638039000601dc6fb846900f21be437f87990f6e032406280bc819337d400184d31be6147c29d40c5802e409c87e40bd9be21f3403d8df280ef37e400b8d6b198e00e400180770df21e6405e8df10f9a0a246f940bd802e33b205dc0171ad600e400184cb099a37d46f984610a3e49d403c4087803a095a041c45d04ee37ca03dd0271cf501ae73d8df280b7000c181830f1bd637bc029c0f31ebd013e00b8d6b0226131428f8232807f1f343cd8046807b000c000882103fe34fc15c8f7c804f103423a844b09b237ec06e906f1bee331c6fc856f08d200542908d810b8a16f41068026806f000c0f681e31b0211246dd402b8906005200bcdf9006e34fc001802b1be2005c6fb81bd1b76) (ReplayFast.packedGroup 6 0xec121406580ca1b3c57f406595a62c5c56183c919aa152c6668afe80c7299c2ef8b0d00c62b0c121869f15a62c5c1e491df0bc62c4a031c0650bc6018a032c2790d62299c2ef8b0d0b1a178c589806915a601cc58b86991e5646ac8ef88170c5a1b1c1e187950bae419c1a88ccb083217a414c81f11f321db46ec40639626177c58680650c8900ee35a803b0b2e229480884ee80772c54579869d007601ac322403b9626018c01d406b80a62c52034c597114a2bfc8fb84ee80cb0184031c631162d01860308b1500761a6458b403b8af617fc35c8591007501862bd906900bb17ec571405b865e42041eb839705860fe40dc8dfe80b31a7435b88130fba1e9440687d50af210ec3de8e550b3a22c41a6846c804f450c3ea87f90fa6398c31b8da30b62389408c8e9a804718dc8d5401f923600164f48005004e278c01189f113ea007c4f585e713da0164345851513ca107c47b4059800a008c36985e721b2277c4f689f113ea201c4f083c9130e13b433a40558c6e1614028d1eb0ccd007e002802713c6008c4f889f509ca007a002c9f3000a27ac011805113e1009e01189f10bf627cc002805113d5008e2f689eb000a17dc4f9401f8da617bc00f85db13d9007e4f286a30cc613fc2a589e70baa142480d400580461ad400f89ed000a009a011c6b5004601644fa402393ea008c0028d6313e1001600286b50486002c4fa805500b100164fa89e9000a1ad402c8055005a001635a8645000a1b6c4fa8631072e3d1a002c9f5000a27ca00fc6450af627cc21790ef101a202c3f38e6313ea18fc00f405993e601644f0824310a227cc02c805313c101664e789f30d32210441f8f2b00b2204c40b89ed0de21e542f189f1063647b431d863d23be493466583cd19f901664f981c70ac901564f9802393c2008c66a854b199a279a029c02d0485014602885f313c5014602988130de20142029cf2b13e9014627282970cd6014c4f080510c8a07d44fa4053863609444e7405182c227a2027c91b15d901362bf84290b65012e1ed83fe808f06cc31883f124460a8424485cf077d01060ed83d2807f18c4227403d92ce20da01cc1c106fe03fc0294029962622dc0148039163a2aec6898869232a04d420f8359007741cc32240398052344c1f68868805700b43224029960e00a401c8b3100560f0c138803b1072152c69e822f06e900ee5988eab1016398c40687e700520a5c5838b23007618b46688434807700ec67b900323c2191201dd1670912150484386451142089c107402b96622c1c014829722ce22dc3c18cd50c5a152c801803b06ea124c01588a08077177c014403996622c1c014829722ce00e473b85a7115d00e656488b715b6002c59483c90c42161c316881f0c2e38fc2a5802b844e06d401a4029960e142458e80291592022456d8e5d1016398c5988d010a96404a014cb1d16622c1c28480290aee15e459186b10cad00a67878ff680470f0c1e4847113bd001632286991e56203440587e71cc6008c4f59073000a27b42529086800b191400289cf1e5620343ea87e71016398c01189eb214615ec13a80278bc627c2011c0230c8a456c843854b0912400c4f340059e56202c731880d0fce1f54005864506a2009c00290a313d6177c82489ec804f15ec2bf89eb0047177c4f640058572002c1a88f2b10261f7440687e706d619144f0802307860f2c1dc82a124b227c42f189ed0c7e172c90481930dee0012011cf2b1016398c34c864511021e0c4f8863f0bc627b200fcd0d0c0e006e1e185cc802f1a6c16e85b4802310f42c085b2800f0f2488d400388ea41ba000c001000e01ac23a8df08003001c000844b082e008a000c0011be2001c00f8df5099a0152000c0171ad600446638039000e00ac6dd800300021034921906f089620ac6fb80d301be12d46fe8df9004e11a47a18a190cc61994105803b1bd634fc19f828f00ae081c45340119bf2001c0278477081a00ac6dd800100a2022c0c58d8100b2005c6b58111003e37d40088df7096e02540018061052a0a6c6fe8ddb1bd60bbc07b86650f3a3c540ec81d71bd237ec6f784d910fd00460039243009d001e0158dbb002e001c014801103163e32008ccc70022005c6b580390036007c6fa8df3000601f2014c01f1bea006c6f98029126a1e7c3db80030a7637e2014c02b1b76001c22a80cd0701006e0158dbb000e37cc6fc851f1bf600a400d8f73041a00ac6dd800703be00fc8dc8d3f1bee015c0268df0805337cc6fc851f1bf600f4663802b1b76001c0ef8017005237cc6fc84610046001c09380171ad600e40158dbb03be007c6fa8df3081201a404a8003007e34fc04b81b9237236cc6fb811301e2013403c8df10df2104436f821b006900fe0158dbb000e077c8dc803a80530834014403d805636ec00381df002e062c014c63302d1004602e8df2800f360400f8df51be6001c6f884a71a7e005c6b58111003e37d425f802b1b76000c0dc8db31bf2074422c8523008e004438b40079b0200f46fb8df3005636ec00080291a7e001c6638481008237ec0ec803f01d202f2020c5671c1500fe0038cc71bf2148c24080171ad6044400f8df5097e01a404a8003000245243ce8725053600fc6f584f91a9213446fe4007803e37d400180071bf100a66c0803d1bee007c6fa8df3097e)))) (q (q (q (ReplayFast.packedGroup 6 0x99405e8a1f232e33044e84027923620d40024007803e001c5118663004e21545128f2b102e1e548cb89d10a4e20d41188007144602f450f805306a223445014027800e288c2b18597000e288c78b8010800f001c0138ead13ed009e512836b000e1b5405e8a1f075a179c50e802713a2188c2f8832f02aa2152013c0070bce287448d8005068602f450f85d306e22152003ca03017e28941e4891b000a212c42385f110aa46640038a1d023215e441188252422498401340079406246c00280bf144a0f242f88855233227440038311017a287c41b89ad0e31001e05e8a1f0d4a096400388d9143902fe05f89d1123600144fb8351144a1abc008839f046e032205fc0bd143e188c7228a18817b02f42f880bd0bfe215451280c3017e0f942f385f705ee2874170826507861a8422740bf944a02f405f86a1018902fe05e88471096246c0028a2510aa15ec50180cb047208d405f826501a227dc1cf86af01a60f0c1c540d3944a215405f82650c6202f436588230bce327c50e40d18c6247c41a186a510461dd43f388051d42181420581151f11032e05e80cb019b17dc13240cb817a280c48d8005144a18c419489f7073e1abc42a835101931c24062c5e71439030e42a8a251236001405e89d10186280c2fb82650c6212f2061c91b000a215411b8a25017a1b541d685e7143a02fc84c8264817f17dc05ec0bd003d016e118805a817b02f413285ed144621545128f2b1f1e204c4e886270666178c3ec863f143902f651180bd10aa124451240bd9446165c5128f2b0c623b3c40587830622398c1e18a19134a280c8f88010817714248ff90130366103c8f48ce923e502ce2668f28816316541c340af805a4052055c241040d00a60148b2e8147015c15d409b813614aa04ec62304c102662c680d081171a7c1e486ee802301ec42a85f10022022c0414097a39e15cc8c4408b86a2473c045809717c206cc125868b0459025e1a8809681170d448e7835b052e08ec1228e91035e2322041c85500f600442f8885506a2022c0418245052e025e91a8be081170d448e7815f10a9020e1a891cf0106094411d821517c21a24116408386a2473c2af8be1052e020c1188255101a20b4483408997360c6c54840118be217b40088c0d011609945c38a9101120052045c5df04c502260168b9b06361a8c88d83c31fce2f82008c5ed04ca00b414b823104a2095412280150d3a022400885df01150046016829704624a0c00a869d0d7220343ba835d068e0d141b188170f2a202c73188130fba17b41328cd90362025c436887114fe2a2c4e88e250c6e368c0998e9703b615340088510812f1ae44058e63052e08c4016806b172a368c2788b8e81171a7435c880d0eea18842c391d10b5208c412a8363025e1802044cb9d00d62a4a041c5df08a101fe2f6826480f7215403ccb4f0be22d3479588130de217b413285df168e18dc3c18e3d03b623144608297004646a412882ed09ce138453880c323da3a2a01cc07917262f943ff8071099e084c73b8039036606ac7a9407980f202045fb8bf9168a0f24132891b15ca179c5f886371b46261c12c83291046209418e87750f023a8449e804513dd01e603c922917c901e65fb8bf904ca1a6435c88170f2a202c731835100f20f0c1eb87831b4622045c9862d17e22fcc0f083e880f348745ec406380c22c5402e8063047601a45864061807617dc589403b80ba018c0308b150076090c5868251053d00ee01d864500ba141c031406180761914031837d00b900ee02e806100763ab458a403b80f22c34030803b00b901e62ef8b0f00ba018c30185f10542326c58a406180ba018c0308b0d00f22c542ef86030b122c3a03cc0610be22c32030cac300ba090c58a8b170af6018c15c889f114618c48348ae315fe179422d8027161d017602e864500f62c4c58b863100f20184586405d80ba2c3c03f806300f62c4c0418ae3103a1094044808b0b4208c4196408b80c60c4463b408980f6018c31186c50dba018c041805d161e2294356808915fe02a42c686230a1232a40ab822906aa124c6f2844281132c5c03d8b13103a018c02e8b0f15a62b0c35283c911b216e2041c05d161e179403186230d8a01ec36e407f8bbe2c3203dc05d0bc62c3a03cc05d0bbe2c3a02ec5ab15a62c5c02e8b151872202c731807915863904680862d0a96018c0058623056644d47f9823f0d1e404c0e940798b56017458a8c39102e1e5440687e7162e2b4c03c864500f61e0c316806306a22b1c586890d227d01e62bf863f0c0e006c3c1405d962e01e45898ad300fe2b0c08c808900b901fe03c8b13162e01fc58685ef15c6020c044c8270de23af2041c07f161a17bc571807916262c5c3508da300f60d4432290490fd21f5c8958af280ff17ec2bc807916262c5c31b906915c501f62bc86371046209441387d50fae1bc48a1814b08ae199a03dc6b300c501e6368914d00c501ce354863700e501de3eb871c80c701e40318b150be22b8c586807b162601dc5878af3162e23dc20f83c480f7018c58a83650c3e40a203cc0630bf62c5203bc0630bce2c52039c3c9156101ae35c880d10261d843788065858a07748f6406380c62c3c58b8065162638f4011807300d22c342a588a5052e0954122884f20262bfa032c0650db201a48578b0c80d3) (ReplayFast.packedGroup 6 0x9a404a808f0da64a1c6ab800d1ab215c42b6924f040a22e46ad80b31a9e147c1db8d4d0d8e2532006c08f012a03941348e4505a2351415c83b71a9a00346a784d9043a34e410882ab0b590036134808f012a355c0d780e704d202b405c80b5016e025404781b70ace1ee40078d551a5a11740b9800c81cf087469c40e581ca039c0e040e98ada1bac7e3850f0a89039e10882050da60aac15a40e5a46e1b4c0d980db8932457a026c91b009902ee36981b92466101c79f404d8bf601343b38e44809b391405d80db0bda18842ed91ad10ba024c48a893312c625a421d86a70c5e013206dc0db22f2256a06dc59722f2023c049889b0ec60cf486e9229119502ee05d917910e902ee31091ad10e9018e01c80db00c602ec53589be81bf188c159814e8177036c05d83c300c6025404983d7139a23843528dc70c9e271a06dc88701b626fc05d83c300c602540478093123622ec06f89a30bda271c072875f058e0c441d4839711c225243558dc71399039606f89a30bda271c04a80930f9e038e30489cc81bf023c04987ec81b7221c031808f012605844d1891b005a22ec12988e08177026c03189a5065e221c4e68063051a26941888095011e024c1cb833b11c2271c1a1826d058e08dc3af89a30f9e058430489be8137246c45d40638072263a00ec5970136090c217801d00d2090c53b869f0d7220343ba891b00c63a8454f812f01750076063851522820074065876911c60cb2065c2b30c461cb406d81e70c31031e34785090a16135a04dc42f0486026c5ae8243085e026c0348a9f01be032c0d78243085e026c9008359018e018c0d58243240210bc5198537063e3e0464982310f55037e121842f0136303a065c243085e026c90080cb01bb01a454f40cb85660efc06586931241032e1df83571a21026e900809a81930d2c0a2409b8b1615240d9809b11120efa034c91b0cfe03241219197127601a2064c91b232e008415c836515fe03162848549036604a42db8888817702ec81640319a3200c46d040bd80222bb2019c0330c46165415886171306186a030c51b0a2a443c1b94039875a17dc48d806100721c0401d406192360ebc064803900c202f42f38ead159200140a980c5087614d40188da1224e35d2064c03912362bea01cc03901bd03162fd8264807317dc062803900c2179c2fd85f120de2154615843b0c22292c06e8c6a818b107c01c80bd1d5a03242fb80c5197629f2062c6d50072032475685f716b62e2c03085790b2e107c36086970d12179c2fd80cb04ca08c4062859d0fa61e2c1908649170a18b47f940cb865e1b544d585fb0d821a2c2f38ead003a1f1c18540c9868601842bc841f017a44bc1af403980c202f406f841f019200e416d91428073032c06f866301c6152c2fd85f10072039460886d50bce17ec83785f10d821a2c2a183f706da1c2c35f40e58daa037c06580e30bf617c433180390bce41bc2a580610d821a2c21d8611147e28d481083f70a85038e03080e31c4a209c37886370cc617ec2f890b9007103262fd80e301be107c03080e501ce0f7406485b081cf179c06f906f01960184756807b0be227f431a8b5481cb17c407180df083e01842f38ead16d615e48a187d30f162cb40a540cb8daa032c14d812c819717c42fd80e301be039406585e720de018431b8311083e198c27a86690ff20db43ea91430071039636a80df0be217ec03080e30c6e107c360869701ca0f0c36588230faa19d48a184e510a9039636a83fa81c717ec06f80610bce41bc38080e317de309431a8a4481c71b54071829b0d821a2c28b81910802257a071c70101be198c10586d50bce41bc360868b1d5a183470a819f09fa41342a2836d17ad032e75680cb042e183206fc6d51979018636a86c10d16145406f841f0e02018405e85e71d5a17c45b68c69155a0d0c11b836081bf1b543608cd70daa26ac7f583c3065e17c42fd85f70e021b0434b85e71d5a064400e8183061608c46398c6f18d2483463640dd81ba1b5410b8d1707ea101c7ff40dd8daa1b0434585171d5a34647d081ed01950186380891b00c1034e48d8af68197085c36a85708193152c26f9020817b04bc36a8640810f1ac409d40578a1a142c1248296809346b406580c9060a1ae440687d51016015c043815d20e6428c1a089b70d7220343ea90a30092202c0ae87e7017a14dc578892f1f1e034205ec7d5214601243f380bd000a214c068c347094a1d5a043cc150a6e28da02bc597060a46540e29095027e107c02b80870aca41cc2f48c54819703240659195041a071484a8ea70a16143406882970492028a068c0c90196333c10683050d72202c73188130de231346278c530c6243d412686668197032c60885371469032e18286b9101a1dd414b81fb0462032c811812f06c62bc429b800481970a5c16f824504aa341446140c98192409c85f88af025e04fc031841f236e1d3c2158dd70749032606480cb146614dc60740cb87da46546218305083e41cc61f40c98d6a0bd447f83991d4e04fc285850d0a361a6420f907312ae30fc14b824906c903165bf843b16b5030e8518644817f1ad42fd839f0be209ba05ed0a3123608dc002407d8d3e2002013c4250939007e03e8da2800f001c132801f0bda215200fc01f1446001c066401f800e009c00f8a250462)) (q (ReplayFast.packedGroup 6 0x6ac02581bf038242141de4005947606cc51d850904b60014431857d147500160028a131cee290a002ca3b14be00a4526800f14ba246c00283e5145e1a8c01b8a5b00862774366831b032a009c5008a231fce0f0c2f4858e806f011c3f1882723e200dc4404029801e0f9401486dd207e0b943624029801e06cc52e8029063627745c38251109900a651786a3001e246c00288630052188401e8a01066a02148b0403d801e28bc35180290a9206cc2a3858710c63f9c1e183df223621842e4837f02ad00a652e8a5b0c860e84014403789e22802014ca0109e2446a007ca4306f246b2004c009001e2034014402ba03e0072007c00f001200a679586b90d3a2532012d0d306b9003e48d802500561d84007808f01261d9c4338ff9116a407c433800900d217b445440258056202c731800f07ca246c02e80250566188c00780090d6a407c44b8029117a1a7405983c3079211c4447402b8eea1d840478093005600dc01e823106c604bc81682c910e900f601b802b00121d840478093052e00f44ad889b10e900f6012808d205a06cc2a48147027222246798034806f00ac00780090ec200941f2808d011e024c20f8037052e00f444d856510ba21d42c681b30a9233340e1888902ae472c48f403d8ec20094007808f012621f47fc899f0c3e407c4bd4037883e1d84118803d0b4a00da01ec77506ba1a0c3ea859c806f026c43e402b804a003c1f28043001e205c3ca8775004a00ac11888d10d260d04348835f013a45ca015c025170e256c41a8008804b018c40680250056002400783e500161f5401b841f0aca166442e85770d62195c4b140378a2a00ac284896280570024012802b1fdd0096012899b006e17b44dd4037801200944cd8297001e270c795880d0ec2023c0498ff904a2220a012c009004a00ae3f4880f00990096012885d005600f42ef89a68057002400783e50016009442e86b1012a024c01585d90c1615dc32b895a8057002400783e50016009442e808d012a024c4cf82970462182c341896906a2414c024837b1c6a22d2012c095012615fc305400f8012009400790ef10b9003e004800f0056090c01285df00123cac4d3402b804a003c00486b90d360d9c42e4025801e20343f38025006e024448d87e7012a024c6b1802b0a5a266c305857f0bc62172015c7e70ec20024047809304863fbc04c889b00550246004899f00a6347201bc91b101a1f9c3ba80370c4a002445a80ad11b500de0168caf116a26ec0488231012a024c7ba835c804b003c01b880d004a029c00482430152266c535897a81671b2c6d1862d24ce2172056c56321a102a6004823b0049029e00482430fce02540498609134e40fc36d8992804b0024121880d0fce025404980250c12269c004829704621f9c04980950c12222c3b0809b811e024c16440258012090c01288951cee21e2012c09b1236009204dc009048620343b0808f01260b24118809b0ec2024c04782c9046200241218775052e235475081b3025e06fc109897a8137002414b895a804b0024121880d0ec2023c04988a9004a024614b8008806f002440687e7001e00dc7f780911f1e246c0154091801e20343ea80370fce3fbc04c8091001200b4322805b106902460468091012a023c18383931b06361c12382311372166c42e8577013636dc0dd8d4681371ac40908349006902660048053110500de01b8099006e00b404d88951cee261204dc80d0ec200240478093014d026600480931936177c42e4037805a266c01e89a6801f00dc007886b0012023c0498f8f11f2026c4068761014d00f60048095012635ec795400f801e02644808009012a024c04d880d10161f9c73189090c1223f423883c30f06368c01e409b80121ae434e88ea801f00dc45f8009011e024c04d886b001e23e403e8763014f158c164409b8012002c02188ee8133246c448809b0bda23e436b8009013224248cb818310d5026e00480990bda23e400e806910d60234191409991fa018c40687e71fde17b447c40638012013602486bc801f023c0498252801300244b880990eca1e4c3af87cf00c60024482804d110e003c04a8093139a026c4e3831b0c1226fc7e6822e8137002400780990ebe1f3c2f689a31fde0de44df4099801201344438063120a023c0498ff9138e17b44d1889b01350136007800900c602440478093013206cc02189cd137e013469882690f4e271c3f886311a69013600480630132010c4df804d0fc6209c00789cd120a023405480a701b2152c2aa85571a02038447082ab22e102660048970809b002404a80931fde268c2f680e3138d00f646c885c801f263c004c063001225540078365011a0312007c955001e0234048808f012606cc812804304d2070469882af055600bc01e82090cb100f6101813d091a3a12007d287001e255201bc91b1121003e00780a9012a024c47a89891326427402180d9083a261429e86310c1245943f188cf104e3902007c1b312a9003605380a9008606ac0d782b30e3200f40198099093500260568009016a024404a80930da601349438e45001a0b540078db5037606e46b68dc30176383c2ba845502fa00dc0fc8cd30e7e120438d84451c19003e91b800f0a7a469a007c6d3246e003c0dc80e8801f1b4c2b8400da46e00343e181b3195a1b4c06d400d81ca) (ReplayFast.packedGroup 6 0x25fc003803f180a22044128781019d00fe48d8aed007e2a444bf8007018a0f0c90f8b4d0686058442a90dd0ee61df4067ce9f002900fe90f8b4d018a303435283c30db60f940618265207e21540688daf007e08c40678c0481a30ae460686a501860f0c48d8aed06860994495801301a23014318845f1b8a088c1788f0d0545034606f858d192503164d28339065e14c40d98be081872f842f69178818300ac42a40bb84aa0a5a05cc35719e502de0418aa2811f1d1c0474019803204b202dc05b0be2309a02dc0b70172004c02b880d0faa016c61790d7083e340a02dc09d016e02e40098057102e1e5402d8ba512362bdc1a8817111a102e605b80b91cbe307a05cc0b70b2e24fc1cf85fb032e035a05bcc3516ae307c02d8ba50792246c57b80b71046209441487750f021e548688ea1127a0fa43bb83ea816f016c5d2891b15ee0274680854b014e205c60980b71e56004a05bc6d30e4e060c33740a79c82340426483c906861e543bd86f507d20fac8688e9301e6073c053409d81a62a6404e8c271f1e004c05b86d3183d02de04e8c271532016c5d280b7186224fc25e8369185e1b142be8c12816f17dc04e8c271532004c48d8f8f15ed027654c85f100260274069405b8072034c00980b9184e090c02b880d09b62a6402d80130172309c1218057101a1f5405b40b98026246c57b809d04762a6205bd0a3005a30ba04ec11b16ae015c40687750bda30c415c893f013a0d741b18341025e476406080411a45027611880c0804703dc25d8090802f18dc2bc836b00ae005c71e8023227e1e0c40982eb0fba1bc43a6814b235212e407b809c810709e43a4915724d1015e48d80571e561ae434e869b0bd230d202bcf2b0d721a7457e8083153a015c35e88d702de0e6202bc6b90d363cac34e8c35129e1af402482cb00ae1452041c0831e561ae434e8c3d0d7a01247c78c2d013f010414b40838d721a6c34e8f2b0bc630d2020c231004a1d8c3fd806500820a8416484af005a09149418231004a1fec333862d19ee020c66d88e32305020e04f842d0d7220343ba8363025e3d02020c231004a1d8c3fd88a10c5a199c02084af0591010611880250ec61fec0328f8f1f362284316866709be020c33483150081020e1b58415081e17cc149829505c6020a020c02d04aa09142c392830bfe08c4012882506d610b435c880d10261dd43ee835d0d060d1415487590eb61d343c38ec30b6a02dc68680411a7902de5f58bc2804b0cf440780248013002476c40b580120532059c009073502be0048d7c815b00243e040a980120c4a053c00922a102760048d4281370024373409980121b8a04bc0090e190256004879681270024782409180121c4a047c0090dd10236004881a810f0fa45cd40018d6202bc0008855010e00041b58010810f246c1328aef159a298434c831b1d9e1914042c56300d5000648d86b1015e16ac132827920ce00041e1808515de2b343948a60810b00241328f8f106a2a4c53f86990f0633544d4876e80eb01b41328f8f0db600b41cb8cff151a2a4c3188f4680db0de42f184511016398c40687e7123601b4577864515ce456c843854b0912400c570406d88a201b436b8237229a2a345458a931016398c8ad854b074501b641a86d712362bbc795880d20861f5406190a309b61e9c5464063908a0d9202ed191160501662f38b02809b14d4607404b92362bfa01ecb07154e3e3c627402986360c1437040038052319c00185fb17c500de0f884df246500a60148037155600f47c78c52807b000c5f1842b0e3e158c0018be306c61dec40b86b90d36177462d403780c6000c5f18977106a017c68883050d7220343f387d5101608e415c8975006631840248e6901a20572001c03718ce179c62d804d006e319c1d8803d1836115421d8e2d00060dda01bc03718ca0c0401b8c65007a1af440687d50bda3a1c6294037809a00dc1b5891b161601642ef8c53084a012a02cc03d0d7a204c3788059177201746a08aaa80bb08ec33186b508aa17f201bc91b16161ad40268b69006e3c5c2b18c5280b3013401e891b16164044632805904620a5c629823715562474624405992362c2c02c8f8116d101668208367005a0a8462d8b2118c1013602c8bb9009a319c48d8b0b007a312436d821300da0174629823b052e05848e18f811d1e41045b4406d92362c2c118829718a6090c11b81371555018e11d8c5280b30134633891b007a0c145858059025e017462985ed04760a5c8ec8c65155608c412a82451c6a01ac1a0809680bb002448d8b0b147a01640988133009a319c01e83050d7620343ea8975106a3a1c21289d7084208d462d86e50bc61fbc63284e500da32c403a82ef098e192a02cc04d18ce246c01e83050d7620343ea8b0b1c363ae41188683052e4354629404d9892179c9148c1b18b610ec51e803d16d2054c018403d807a314c02c85f118cd00f601e8a3d0a6a306a01ec03d009a2da201ec059007a319a02cc5331835013648d8b0b06d600dc48d8b0b0bce316c2bc804d2286107c28a851b0a0204bc71d404d98b61f4c3ed877b08dd00de22a859718ce00747c78036809711540b68b69007a319c7c78aab18360c14299805903e6316c63086230bc609e463280870c5a01b201ece5f189100de0b78aaa8053246c585400f87b6))) (q (q (ReplayFast.packedGroup 6 0x541a883b905420eec2f68c6318be30640418013239a1fa43eb85f300de000200ac5ed18c6000c554896d0c4217cc00084e50bbe004c31b86a11d7a13fc33a87f90ff6076c62383c30ec21f5c73b8bb7231a01cc1e5835107723064150854d05220b147fc883b01420052003c3c90ee61dd4731878f000e340201acb5f0bd62d92011c5f1146900862fd8000802330442f58c16801b002c1598623077a00341964007861a0faa000c0070022179c000401180222f9a00acec9012100460088bef000f001c72280008023004400380011236010c36282650da600ea008c021000e00040088e45150d0046008834306d6008435080070002257c0218e4504ca00540118823104a209c3ba878121a20d7c8bb8231025e011401b803517d100de5c3832d0196031c3b48518806b1f9c2bf8805064a47342828503043e023a011c11917210046003800112be010c13280110d8a1b4c5c840118c6e004401a8067006e0f341e58047225a26e41a287d30faa099c73187f91d92389433380230cd1011e02383cb079a019c2bc86370d4208e411a883b0e961d4c3a687a301260c7433487f90ff61fdc3ea87d71cc6450c0a58e25080a3e8c04c8525068e1cba023c5790c6e1a8402385c70b6612ec02840478972131472540378c6e420c33a88230faa32da01ac5790c6e1a84017c5b50fbe1f5c3ea87fb04f6450a010c0210086099431b802f006a001c000895f005e010c132802116660d4400086af00220e7c11b8708806b12f4008402f800e00044af891b159a1a84010804304ca18dc18d911b07862af41a8803500021abc13286370d4247b41cf87fb00ee0e22010c037005e215448d800123260082021c5f7000100de00080730199008601c8acc800f0004066891b000e0084000839f032e2b8a010c021000e2b343618abd006e19143118a6115de0c6c88e8ae10a96114a01bc007157a008456686c3006e215481f8a6106360e845774037800e2af40108007159a2bbc8f888230fce011c5704007800e00d642a802f8be20002003c001019a00bc0038a9300422e7400084db17de1e3c3fc8ccb006e3962003c001019a010c0178001000e0e7c2f38035009e01a631b84bc809f00040cb8be6806b00040cb8a86800f00bc2cb86630c56013c5388a87150a0d0c8fb8015006a001a027c31b046e4584463857d1681010e01785970cc618ac01088e70afa2e3a017c623005e2fa40178bef0086165c017891900024a1c1328bd70a1200547538007007e2d0c1cf80d6807f054c01f404380422e44017c02f2452000201fd1f11b5624f2017c02f0b2e05ba017c02f00024a1c311803f0086107c45780028087099400085e7128630041a7827c807f165c01f9179168100fe1a18015000e008401a9179171d00d636183c90ac100be31180210d862d245cb8c0706860f245ee801523ee158400340218072000601f80011236008401a8855085e00bc577864500ae20343ea88130de21f9c034806d04c900be01f8001006a21542178057102e1e5440986f1101a1f9c3ea8021009e01b403a8265002e01a45fd8bdd008614240178147047901a686b86311342478a027c855085e015c40687d5180e435c20f87e7094a000c9118509205a00bc0368147047a0b82021cb97132e2f7201ac03f0002008401a85970236004201ac91b0c8a17b413280350db6084c4194035923608ec53086450bda0994566831b1d9e2bba010c02110aa01ec0008364804300fc000842f00ae202c731880d0fce1dd43ea891b17d22b8c86b841f1d5e008413285e317ce10e41a09049235a3122010c03f00ae20343ea90d7083e203c00a85150d3a1a4c2848c490c620312000c03f00862154027800100d2008436e8183150d00860298854800300fc021804f010200b40218855009e00fc040891b004201fc0428035041a465409f8ea7038a0e74323868f0ed20004184856e806b00fc42a891b004201fc01a80858afa022201ac03f010201fc0108085006902265428f8f15c100d601f808106a2015c40986f104ca17f414382790d62000434a813b07220a6414e82930a1614343168653016200d43338bab09be02940864085840a08442fe82790d62093a03fc03f01020084198404f808600fc30f80c1007e010c03f804f10aa014c5438021064501fe036885480f30804191404f90aa01b40344043807e246c021807900fe015c40986f1101a1d8404f829704620194027407980860dac2cb8011007e246c11d8a60809f00b456640438bda00fc132804f00f21a7c0428042810f0464053407b847600fa027c03f1236165c03d804f101a1dd404382970462434457140878b2e01ec14b823121a20584566404f807e165c43d807a808700fc2cb807b0d3e1ae42cb891b00f620343ba80430462094446e4043852e00fe0278be1017a303442a803f1736030c13280431522022411b8195169a06cc1a88fe7077e0f0c1508219010d010e05e8c0d10aa030c132803f002a1a8c0218ccd23fe30142a58489087d02f605e8bed17c22e1c0b140bd817a04bc8138be0817b00fc06182650112165c1ad80cf010e1e3c3ba80bc819f0f0c01f8b9b019e1dcc7318be1199a3f9c2a58b4d1a023032067c59706b602f675080bc818b1fa44128778807f2fb448d8aed0186099490f8b4d068603141e18c0d0d4a) (ReplayFast.packedGroup 6 0x1bc440687e71f7d004e5d78bb30c620d44062400d8012003400a8019002600740014013800a003c7c78baf0026313200cc01900060024006800500360094767401b800a003c0058057102e1e54406876117662a948d7801b058900960028699001e00240058057101a1dd400a800d1016398c3f3801d06362ecc1ae888106a21a0c1e182fd077100760028699001e002c02b880b1cc620343f38aa511020d441e19049016e0eea00cc563000900560068005001e002448d8ad10c8a2994009c31b1d9e000a006c00d12362c1a006c00506b600f42b1800f000a002462e800b00ae202c731880d0fce1dd41ae8341001a315c8248002801b00141ad85df00790026002891b0032002401e800912d60cc4002800f00122ed44b58019189e2d9434f800d227e08c4016400d8012003c06582b30c46315c2c68837064e0dbc28a4009801e001400e8013000600547c780091502009400687830cfa18b441b8bb0801b003c478800507860032012c00f000a004c00a8f8f00122a0447883308013001400980151f1e000c795880b1cc6205c0128239046a021c0198a7510e6005c551835100121e0c1e180368013163435883510d2a140413c8f2b101a1f5434c862d0c7618f42eb85e908660004210802907863354377831d001100de04183ba80133cac40587bb0d321b1c70881cf0166002429980b50a5d00ce00e8623044a0cc40028003003a188c1128699001e00b638c88150019005600280031e56202c731891b001e2b440168033158210dc08c862d002900ce001802d12362274198402d801e246c56880051e56205c3ca88130de21a64532831b0de6477c8d28b0307862b04014c27906a21ac47ab83908027000c00c895d000a3cac40588171cc600a419880128053001479588170f2a204c378800f175e2a8418d91af199600a43798e59234a0f0c1e583cd0d8e18b431d8c4b01ea2d7c833858d011a1ac413c8351053237b42eb91cb1ccd007611880050032003c00e8025106a2eba012c00500323c5c41a895d16be015c012880d0ec61e443ba835d06820cc455082c5208e46ba00ec2310006246c00c8b01000a003c56886991e5641d440986f1083e12ac72c8515018e299200cc91b001e001411d8019176a2b44540802d0462010478b8b368033001414b8005003200745b28057101a1dd411d891b160e02ec941823106c604bc12291d9120e0ecc66d401d805a08c40028019003a000c34c806b000a08ec53a8057101a1dd41ae86830bbe2a5455185690be60002016c2970009007611d891b1582299402b880d10261d84378856300c9006600180050476246c1e4801912ca2c1c553807d01161e44412831907d6390468081cf099202a43a085631a5e3e040bb84488033001404580050476246c18d811b14c9005641b8b0280272d7c0078baf0006032408c80a71601003e0078005002642844ae8faf0039004e00780050032004c197801504860f5c6cc84ee802b001400180150032004c197800f05fe1e0c1e189a5187d005600c8013001e00140298a6b187d004e0078005002a014c61f802d000a014c007801306f2313a00ac00f123600140018699002a3cac1a08351101a204c40582430eea1f9c3ee8e6312b22d7c5808c4b05fe31342bf91dd210e456c21c8ea11e2e16cc10f81150816011429286ed0135006600780050066006400283670486003c0198c4d16be256400183e5057200dc6b18c4e806f3cac4058e6310261bc434c88811d9e478c36483d1079e02ba019c655000a0d9c121800f0bc6313c61f8013800a000c795880b0efa090c48d800f16022d7c898812f06861a641099207002606fc7b39155146a359414c8903182100661b3824300060d946858c4d0db635a42f18c4e802b003c002800306ca342c79586db101a202c87487e71cc6090c62590491899003e00a800f02c2012a00ac005001e0584016811b16b9003e00a80051236003c2f686db04262c1c874811b16c90056002823b06ca001400186db042635a448d864521d2046c5b1401387561b6c1d4801911d219b2007c00504760d92002c003188e0054628803b16ce1a940238c6300862aa460c80050002109427288f70b86004c62f883714d618b48c685b8800b010c5548c19008e318c48d8b0900762d9c01b8005188e003c5db803f18be032c019805f1109010e0238c6300762d9c48d8c47161200546288237032a2edc007c6db0426003c2b88f5300e100ee01b8005188e005401d82131cee00b40a4862b2016010a01dc9730076011e01b80050bf2010e623801518a221140008535183100ee01d8c5f0662318c5db891b161200546288aa9046e0c6c0138001008618dc2f4801280870054628891b097a2c2201dcc63176e246c584801518a218c401d84bd155100ee00a8c510af618c4834800106a225cc60c86a3018a1f4402f8d11055e09cc055824100c2197c0094037988e00546288ccf038a0834753919518c6028c34980c7083e306462f86a30c623bfc0624015802a2e1c2f68c6318be177c00985f300063064000806f23d63af200ac5ed18c62aa4001801518be18c401b803b24422edc18d911b0d46306201dc5ed18c600dc001801518be2d9c3528881104a1e041b280d5000a246c58483431d3e306201bc01506ca0f0c01b828d0532269201bc3c3231a)) (q (ReplayFast.packedGroup 5 0x2e00280350de62d82003c01d0012000c00980050da6001c00585e70026000c5b2806916c10076009823700060074622819516ba0d4400286af073e179c3848c40803b04ac0024017801a2d7a009c01307ca424c00280bf002625446078003002a0f945ae86850686054c74f89910efe1bd43c08d190a9e1dd441487911d4239041f483eb025e02b40f8817d0a3609ac7398da88027004c00b8aa1000a000c00d8aa300122a9c01086370af241a200dc5e70009005e009800b002e00662fd8004802f000400b80050da6060c9438001000600641e48b65072a2d8a00cc001000600645b28b6316a2139435183c6803300143698003002a0d0c00c8561182d00661a18003002a001400f86d30ac2179c02d4017800a1b4c0c18003189a2d7c35283c9002e189c627863109ca16e200bce450009004e00280130da640fc00980150b2e00340018a75068629d41e480050da6158454a4013802a165c00680050bd6005c2f78d19000213d40268013181e13943874017801a2d7200ac017002a275411b8005001228e418d80270041005e0118004802b0014943801500060014519801707c628d200bca37147218c4002857b20d2008200ac005246e28ca009c005001f31142f58c3e801b002c61f85f10009002e9148004801317dc002c00300120014007800d001617b40098009000a003c006800b0c3e00aa003c00721b90036002800900ae203440587d50fce398c00680150572005c851891b06a241242f1805c802f00140068015057217fc02b88170f2a202c731880d0fce002400783650bda2ebc1a89049189600a41e183df07c233541f584f30b45005600a8351000a015c4058e63101a1f9c00690490012189c80f8c410bc6002200ac00d000a015c4058e63101a1f9c00483512092178c551400d801a005400b800500120de406e4017800a00240248062802b00242f68c4d001217b4009c379187d003600680090c4e407c621891b00f20022006c23b00090026002800d0476004c004891b1601002600280030d32003c00980090016015c40986f1101a1f9c00a891b1f7e2c1a00ac01300120a12009c00d0572001400780090016015c40687e70eea1f5440580030d32004c4b28c5d189e20d42bd90d70472107c7578423094a06b43434013800a000c34c800f0012002c02b880d0f5e1f544078013002a31344b08835002e315460a802907861e0c66a863b0a9e17a40008421084a1bbc18b831d0cca025404b87050f523db424584b2802b003c00480050016015c00186991016398c40687e711020f0c00a8351209244340418c4a802b001400480030d32003c00580571026) (q (ReplayFast.packedGroup 4 0x3400380050006137c00088311759000e0068007000600245da40018016001c0068b37140e2e7c0a98019000214d400285e7006210ec5d84003801a001c5d7800300362ec2001c003001a0064000800700aa2e7a006c0390009002e0028039000e00141cf81971759001e48d8007000a002c2f88b008017246c0038005000617dc583800b0c6e0162005c007000a016400380050bee2c1c00185790d42002c12f802e8017001c0058ac1000a17dc583839f0006003400f8020801b0014357910a8017001400180070012002c48d8b0714ca01cc02c400b9236001c0048b07000a000c005864523e2208c64f80588017246c0038005246e2bfa003c005000e002c23586d3000a179c620400b8016000c00686a50686001c2bc8ea7232a140420f8ecc801b00142fb8005000e003472f8c45000e003400580051cbe000c8ca841f0bf6179c0008c4111ee303a006c00f000d002e003800d0016003e06a8b5c8017000c00380050022002c00740119d4e1a4c369820d1a12101c1c1400b987e0f2400285ef000213942ed86751881001e0098003000a001c0068011002e2d7401a86d30bb62d8400586370fee0e9c73181f1240a3892008c00700260ae40018015000a0d0c1e4801b003a1b4c2b0809d00e6004200ec005187e31042f580731889) (ReplayFast.packedGroup 0 0x214244578b1b036647fc442840f01720542000c0050be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30494 : (runProg 6 (evenMask 217) (s30494,get4 s30494 0) p30494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h78 h84 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4811,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1658 u94 94),(R Z5701 u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2732,Z7613,Z2732,Z2732⟩⟩,⟨⟨Z182,Z4235,Z182,Z182⟩,⟨(R u84 Z1001 84),(R Z5239 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1857,(R Z5856 u127 127),Z1857,Z1857⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z365 71),Z4459,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5391 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z6870 u108 108),Z2083,Z2083⟩,Z3357⟩,⟨⟨Z564,(R Z4657 u48 48),Z564,Z564⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨(R u57 Z2521 57),(R Z7217 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z819 1),Z4846,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1715,(R (R Z5798 u48 48) u107 107),Z1715,Z1715⟩,⟨(R u126 Z2803 126),(R Z7734 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4286 u48 48),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1023,(R Z5286 u45 45),Z1023,Z1023⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6741,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z422 65),Z4498,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5408,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,Z3422⟩,⟨⟨(R Z598 u108 108),Z4686,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1430,(R (R Z5618 u48 48) u107 107),Z1430,Z1430⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7274 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3987,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R Z4885 u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R (R Z5818 u45 45) u48 48),Z1787,Z1787⟩,⟨Z2837,Z7798,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),Z4321,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5319 u45 45),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6789 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u106 Z481 106),(R Z4609 u107 107),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1235,(R Z5446 u45 45),Z1235,Z1235⟩,⟨Z2336,Z6976,Z2336,Z2336⟩,Z3472⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4718 u127 127),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5645,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u116 Z2645 116),(R Z7419 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3729⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨Z928,Z5196,Z928,Z928⟩,⟨Z1827,(R (R Z5834 u45 45) u127 127),Z1827,Z1827⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z333 71),Z4363,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u94 94),(R Z5355 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z2033 38),(R Z6841 u28 28),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3318⟩,⟨⟨Z525,(R Z4633 u45 45),Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5483 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7043 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3528⟩,⟨⟨(R u71 Z739 71),Z4786,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1591 93),(R Z5685 u45 45),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2697 116),Z7547,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z795 78),(R Z4831 u48 48),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1672 1),Z5705,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7627 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4250 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5252,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1871,(R Z5865 u127 127),Z1871,Z1871⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z369 71),(R Z4467 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5395 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6880 u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3375⟩,⟨⟨Z574,(R Z4663 u48 48),Z574,Z574⟩,⟨Z1389,(R Z5505 u127 127),Z1389,Z1389⟩,⟨(R u121 Z2541 121),(R Z7244 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z4869 u48 48) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),(R Z5803 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2816 126),(R (R Z7744 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4291,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1049 u29 29),(R Z5290 u45 45),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6753,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5412,Z1212,Z1212⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,Z3428⟩,⟨⟨(R u78 Z626 78),Z4694,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1435 84),(R Z5622 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2611 u122 122),(R Z7283 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,Z4890,Z897,Z897⟩,⟨Z1791,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1791,Z1791⟩,⟨Z2848,(R Z7823 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),(R Z4334 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5324,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6810,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4615 u107 107),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1265 121),Z5450,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3498⟩,⟨⟨(R u7 Z707 7),(R Z4726 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,(R (R Z5673 u48 48) u107 107),Z1560,Z1560⟩,⟨Z2651,(R Z7446 u28 28),Z2651,Z2651⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4192,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5203,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,(R Z5838 u48 48),Z1836,Z1836⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4434 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5359,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u48 48),(R Z6845 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3325⟩,⟨⟨(R Z544 u107 107),(R Z4639 u45 45),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5487 u45 45) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2490,(R Z7078 u108 108),Z2490,Z2490⟩,Z3545⟩,⟨⟨(R u71 Z746 71),(R Z4792 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5689 u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7568 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z799 78),Z4835,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1694 65),(R (R Z5790 u45 45) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,(R Z7692 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4263,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5256,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z389 1),(R Z4480 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5399 u48 48),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6887,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨Z583,(R (R Z4670 u48 48) u127 127),Z583,Z583⟩,⟨Z1393,(R Z5591 u48 48),Z1393,Z1393⟩,⟨(R u121 Z2548 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4875 u107 107) u127 127),Z864,Z864⟩,⟨(R Z1761 u102 102),(R Z5808 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2827,(R (R Z7755 u28 28) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z305 7),Z4298,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1056,(R Z5296 u48 48),Z1056,Z1056⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6759,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,(R u121 Z3059 121)⟩,⟨⟨Z443,(R (R Z4590 u45 45) u107 107),Z443,Z443⟩,⟨(R u84 Z1220 84),(R Z5416 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2214,Z6920,Z2214,Z2214⟩,Z3441⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1440 84),(R Z5627 u45 45),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2633,(R Z7289 u108 108),Z2633,Z2633⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4894,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u107 107),(R Z5826 u45 45),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2855,(R Z7843 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),Z4345,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1106,(R Z5344 u45 45),Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z6822,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3301 126)⟩,⟨⟨Z500,(R (R Z4621 u45 45) u48 48),Z500,Z500⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5473 u45 45) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2423 u45 45) u48 48),Z7017,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),Z4772,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1572,(R Z5677 u107 107),Z1572,Z1572⟩,⟨Z2657,(R Z7452 u28 28),Z2657,Z2657⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4207,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z944 84),Z5210,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1844 u52 52),(R Z5845 u48 48),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z341 7),(R Z4440 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R Z5382 u45 45) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R Z6852 u108 108),Z2074,Z2074⟩,Z3335⟩,⟨⟨Z548,(R Z4643 u45 45),Z548,Z548⟩,⟨(R Z1363 u28 28),(R Z5491 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7133 u28 28) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3550⟩,⟨⟨Z758,Z4796,Z758,Z758⟩,⟨Z1637,Z5693,Z1637,Z1637⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7589 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z809,(R Z4842 u48 48),Z809,Z809⟩,⟨(R u65 Z1701 65),(R (R Z5794 u45 45) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2769 u125 125),(R Z7714 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4282 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5280 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1921 u102 102),(R Z6727 u108 108),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z401 1),(R Z4488 u48 48),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1196,Z5403,Z1196,Z1196⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6891 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3413⟩,⟨⟨(R Z594 u108 108),Z4675,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1426,Z5595,Z1426,Z1426⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7261 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z4880 u45 45),Z884,Z884⟩,⟨Z1770,(R Z5812 u107 107),Z1770,Z1770⟩,⟨Z2832,Z7777,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z310 7),Z4306,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4599 u107 107),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u84 Z1225 84),Z5437,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2262,Z6940,Z2262,Z2262⟩,Z3449⟩,⟨⟨(R u78 Z680 78),(R Z4707 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5631 u45 45) u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2638 u52 52),Z7387,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z4898,Z909,Z909⟩,⟨Z1820,(R Z5830 u45 45),Z1820,Z1820⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z329 71),Z4356,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,Z5348,Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6834,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3305 126)⟩,⟨⟨Z515,(R Z4625 u45 45),Z515,Z515⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5477 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7024,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z4778,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),(R Z5681 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2693 116),(R Z7483 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3780⟩⟩,⟨⟨⟨Z163,(R Z4227 u48 48),Z163,Z163⟩,⟨(R u84 Z952 84),Z5216,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1850 116),(R (R Z5849 u48 48) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u71 Z361 71),Z4447,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5386 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u102 102),Z6862,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3351⟩,⟨⟨Z555,(R Z4650 u48 48),Z555,Z555⟩,⟨Z1372,Z5496,Z1372,Z1372⟩,⟨(R u57 Z2509 57),(R Z7192 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4804 u107 107),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1653 u94 94),(R Z5697 u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7593 u28 28) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),Z4826,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1659,Z5702,Z1659,Z1659⟩,⟨Z2735,(R Z7614 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u84 Z183 84),Z4239,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),(R Z5249 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1860 116),Z5857,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),Z4462,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5392 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z6874 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3359⟩,⟨⟨(R Z569 u28 28),(R Z4658 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1381,(R Z5502 u127 127),Z1381,Z1381⟩,⟨(R u57 Z2524 57),Z7220,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4847,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1718 38),(R (R Z5800 u48 48) u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u126 Z2807 126),(R (R Z7737 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4287 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1044 u29 29),(R Z5287 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1928 38),Z6743,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z424 65),Z4501,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5409,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,Z6896,Z2198,Z2198⟩,Z3424⟩,⟨⟨Z599,Z4687,Z599,Z599⟩,⟨(R u84 Z1431 84),(R Z5619 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2598 116),Z7275,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R Z4887 u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R (R Z5819 u45 45) u48 48),Z1788,Z1788⟩,⟨Z2838,(R Z7799 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1097 u30 30),(R Z5320 u48 48),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u106 Z482 106),(R Z4610 u107 107),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1239 57),(R Z5447 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6982 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3475⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4719 u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1553,(R Z5646 u127 127),Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z7428,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z5199 u107 107),Z932,Z932⟩,⟨Z1829,(R Z5835 u45 45),Z1829,Z1829⟩,Z2878⟩,⟨⟨Z334,(R Z4366 u127 127),Z334,Z334⟩,⟨(R Z1127 u94 94),(R Z5356 u48 48),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2036,(R Z6842 u28 28),Z2036,Z2036⟩,Z3319⟩,⟨⟨Z540,(R Z4635 u45 45),Z540,Z540⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5484 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7049 u108 108),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3530⟩,⟨⟨(R u71 Z740 71),Z4787,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),(R (R Z5686 u45 45) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7548 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z796 78),Z4832,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1677 1),(R Z5706 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7648 u28 28) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z189,(R Z4251 u127 127),Z189,Z189⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5253,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1897 u45 45),Z5866,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z370 71),(R Z4477 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z5396 u45 45) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6884,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3382⟩,⟨⟨Z577,(R Z4664 u48 48),Z577,Z577⟩,⟨Z1390,(R Z5507 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2542 121),(R Z7248 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3895,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4870 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1752 106),(R Z5804 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2821 u102 102),(R Z7749 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),Z4293,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1051 93),(R (R Z5291 u45 45) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z6754 u28 28),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5413,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2210,Z6910,Z2210,Z2210⟩,Z3430⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4695,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u84 Z1437 84),(R (R Z5624 u107 107) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2613,Z7284,Z2613,Z2613⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,Z4891,Z899,Z899⟩,⟨(R Z1813 u107 107),(R Z5823 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2851,Z7824,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z321 71),(R Z4339 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z496,(R (R Z4618 u107 107) u127 127),Z496,Z496⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5451,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2401,(R (R Z6997 u28 28) u108 108),Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u7 Z710 7),(R Z4730 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,(R Z5674 u107 107),Z1562,Z1562⟩,⟨Z2652,(R Z7447 u28 28),Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),Z5204,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1839 u52 52),(R Z5840 u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z4435 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5360,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R Z6847 u28 28),Z2061,Z2061⟩,Z3326⟩,⟨⟨(R Z545 u107 107),(R Z4640 u45 45),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,(R Z5488 u48 48),Z1341,Z1341⟩,⟨Z2500,(R Z7097 u28 28),Z2500,Z2500⟩,Z3546⟩,⟨⟨(R u71 Z748 71),Z4793,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5690 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2703 116),(R Z7578 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z800 78),Z4836,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1695 65),(R (R Z5791 u45 45) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,(R (R Z7693 u28 28) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4266,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5257 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1914,Z6716,Z1914,Z1914⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z392 1),(R Z4482 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R Z5400 u48 48),Z1184,Z1184⟩,⟨(R u106 Z2171 106),Z6888,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3388⟩,⟨⟨Z584,(R (R Z4671 u48 48) u127 127),Z584,Z584⟩,⟨Z1421,Z5592,Z1421,Z1421⟩,⟨(R u121 Z2550 121),(R Z7254 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3927,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R (R Z4876 u45 45) u48 48),Z869,Z869⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨Z2828,(R (R Z7759 u28 28) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z306 7),Z4299,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1058 93),(R (R Z5297 u48 48) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R u38 Z1947 38) u54 54),(R Z6760 u108 108),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z454,(R (R Z4591 u45 45) u107 107),Z454,Z454⟩,⟨(R u84 Z1221 84),Z5431,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2250,Z6926,Z2250,Z2250⟩,Z3443⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4703,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1443,(R Z5628 u45 45),Z1443,Z1443⟩,⟨(R Z2634 u52 52),(R Z7322 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4017 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4895,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u107 107),(R (R Z5827 u45 45) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,(R Z7845 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),Z4346,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5345 u48 48),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z503,(R (R Z4622 u45 45) u48 48),Z503,Z503⟩,⟨(R u121 Z1276 121),(R (R Z5474 u48 48) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7018 u108 108),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3506⟩,⟨⟨(R u7 Z719 7),(R Z4775 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u29 29),(R Z5678 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2658,(R Z7464 u108 108),Z2658,Z2658⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R Z4221 u45 45),Z141,Z141⟩,⟨(R u84 Z945 84),(R Z5213 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,(R (R Z5846 u48 48) u127 127),Z1845,Z1845⟩,Z2914⟩,⟨⟨(R u7 Z342 7),(R Z4442 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5383 u48 48) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z6856,Z2076,Z2076⟩,Z3337⟩,⟨⟨Z550,(R Z4644 u45 45),Z550,Z550⟩,⟨(R Z1364 u28 28),(R (R Z5493 u48 48) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2504 u110 110),Z7153,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3563⟩,⟨⟨Z764,Z4797,Z764,Z764⟩,⟨Z1638,Z5694,Z1638,Z1638⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7590 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4843,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),Z7715,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4283 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5281 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1922 u102 102),Z6731,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z402 1),Z4490,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,Z5404,Z1197,Z1197⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6892,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3415⟩,⟨⟨(R Z595 u108 108),Z4679,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1427,Z5596,Z1427,Z1427⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7268 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z886 u20 20),(R Z4881 u45 45),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1773,(R (R Z5813 u107 107) u127 127),Z1773,Z1773⟩,⟨Z2833,Z7779,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z312 7),Z4307,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,Z5308,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6785,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u106 Z476 106),(R Z4602 u107 107),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1226 84),Z5439,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6953,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3469⟩,⟨⟨(R u78 Z683 78),Z4711,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5632 u48 48),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u116 Z2640 116),(R Z7413 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,Z4899,Z910,Z910⟩,⟨Z1822,(R (R Z5831 u45 45) u127 127),Z1822,Z1822⟩,Z2874⟩,⟨⟨(R u71 Z330 71),Z4359,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,Z5349,Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z6835 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z518,(R Z4627 u45 45),Z518,Z518⟩,⟨Z1288,(R Z5478 u107 107),Z1288,Z1288⟩,⟨(R Z2449 u107 107),Z7026,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3522⟩,⟨⟨(R u7 Z725 7),Z4779,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),(R Z5682 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2694 116),(R Z7491 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3783⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4228 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,Z5218,Z969,Z969⟩,⟨Z1851,(R Z5850 u48 48),Z1851,Z1851⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5387 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u102 102),Z6864,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3352⟩,⟨⟨Z557,(R Z4651 u48 48),Z557,Z557⟩,⟨Z1373,(R Z5498 u127 127),Z1373,Z1373⟩,⟨(R u57 Z2512 57),Z7195,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z4805 u45 45),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R Z1654 u94 94),Z5698,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7594 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z788 78),(R Z4829 u107 107),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u1 Z1663 1),Z5703,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7615,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z185,Z4246,Z185,Z185⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5250 u45 45),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1863 116),Z5863,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),Z4463,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5393 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6875,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3372⟩,⟨⟨(R Z572 u28 28),(R Z4659 u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1386,Z5503,Z1386,Z1386⟩,⟨(R u121 Z2535 121),(R Z7223 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z4848 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1724 38),(R (R (R Z5801 u48 48) u107 107) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 Z2809 126),(R Z7741 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4288 u48 48),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1046,(R Z5288 u45 45),Z1046,Z1046⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z6744 u108 108),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z427 65),Z4502,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5410,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2200,(R Z6897 u108 108),Z2200,Z2200⟩,Z3425⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4690 u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1433,(R Z5620 u107 107),Z1433,Z1433⟩,⟨(R u116 Z2602 116),Z7277,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z4888 u48 48) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1789,(R (R Z5820 u45 45) u48 48),Z1789,Z1789⟩,⟨Z2839,(R Z7808 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),Z4323,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5321,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z6802 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u78 Z483 78),(R Z4611 u107 107),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1244 57),Z5448,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6986,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3489⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4722,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1558,Z5647,Z1558,Z1558⟩,⟨(R u116 Z2647 116),(R Z7434 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z5200 u45 45),Z935,Z935⟩,⟨Z1831,(R (R Z5836 u45 45) u127 127),Z1831,Z1831⟩,Z2888⟩,⟨⟨(R u7 Z335 7),Z4422,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),Z5357,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z2042 38),(R Z6843 u28 28),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3321⟩,⟨⟨(R Z541 u107 107),(R Z4637 u45 45),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5485 u45 45),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2488,(R Z7072 u28 28),Z2488,Z2488⟩,Z3531⟩,⟨⟨(R u71 Z742 71),(R Z4790 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z5687 u48 48),Z1606,Z1606⟩,⟨(R u116 Z2700 116),(R Z7553 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z797 78),Z4833,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1689 65),(R Z5707 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2746,Z7661,Z2746,Z2746⟩⟩,⟨⟨Z194,Z4254,Z194,Z194⟩,⟨(R u84 Z1007 84),Z5254,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1908,(R Z5868 u127 127),Z1908,Z1908⟩,(R u121 Z2957 121)⟩,⟨⟨Z386,(R Z4478 u107 107),Z386,Z386⟩,⟨(R u71 Z1174 71),(R Z5397 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6885,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3384⟩,⟨⟨Z578,(R Z4666 u48 48),Z578,Z578⟩,⟨Z1391,(R Z5589 u107 107),Z1391,Z1391⟩,⟨(R u121 Z2544 121),(R Z7250 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3911,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4873 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1753 106),(R (R Z5806 u107 107) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2825,(R (R Z7750 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4294,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1053,(R Z5293 u48 48),Z1053,Z1053⟩,⟨(R u38 Z1937 38),Z6756,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z3046 121)⟩,⟨⟨Z436,(R Z4510 u127 127),Z436,Z436⟩,⟨Z1217,(R Z5414 u127 127),Z1217,Z1217⟩,⟨Z2212,Z6911,Z2212,Z2212⟩,Z3433⟩,⟨⟨(R u78 Z629 78),Z4698,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1438 84),(R (R Z5625 u45 45) u48 48),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2629,Z7286,Z2629,Z2629⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z4892,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R Z5824 u45 45),Z1814,Z1814⟩,⟨Z2852,(R Z7827 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),(R Z4342 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5340,Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6813,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z497,(R (R Z4619 u107 107) u127 127),Z497,Z497⟩,⟨(R u121 Z1270 121),Z5452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2418,Z7003,Z2418,Z2418⟩,Z3501⟩,⟨⟨(R u7 Z713 7),(R Z4731 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,(R Z5675 u107 107),Z1563,Z1563⟩,⟨Z2655,(R Z7448 u28 28),Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4205,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z5205,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1842 u52 52),(R Z5843 u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z339 7),(R Z4438 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5361,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,Z6849,Z2064,Z2064⟩,Z3327⟩,⟨⟨Z546,(R Z4641 u45 45),Z546,Z546⟩,⟨Z1352,(R Z5489 u48 48),Z1352,Z1352⟩,⟨(R (R Z2501 u108 108) u110 110),Z7112,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3547⟩,⟨⟨(R u71 Z749 71),Z4794,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5691 u48 48),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7585,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z802,(R Z4837 u127 127),Z802,Z802⟩,⟨(R u65 Z1698 65),(R (R Z5792 u45 45) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2766 u125 125),(R Z7708 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4267,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5277 u45 45) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1919 u102 102),Z6723,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z396 1),(R Z4483 u45 45),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1186,(R Z5401 u48 48),Z1186,Z1186⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6889,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3390⟩,⟨⟨Z586,(R (R Z4672 u48 48) u127 127),Z586,Z586⟩,⟨(R u84 Z1422 84),Z5593,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2551 121),(R Z7256 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3939 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R Z4877 u45 45),Z873,Z873⟩,⟨Z1767,(R (R Z5810 u107 107) u127 127),Z1767,Z1767⟩,⟨Z2829,(R (R Z7763 u28 28) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z308 7),Z4303,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1067 93),(R Z5302 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1977,Z6761,Z1977,Z1977⟩,Z3071⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4594 u48 48) u107 107),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1222,(R Z5434 u107 107),Z1222,Z1222⟩,⟨Z2251,Z6931,Z2251,Z2251⟩,Z3445⟩,⟨⟨(R u93 Z644 93),Z4704,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R Z5629 u45 45),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2635 u52 52),Z7337,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4018 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4896,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,(R Z5828 u45 45),Z1818,Z1818⟩,Z2864⟩,⟨⟨(R u71 Z327 71),Z4347,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,Z5346,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6831,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3303 126)⟩,⟨⟨Z509,(R (R Z4623 u45 45) u48 48),Z509,Z509⟩,⟨(R u121 Z1277 121),(R Z5475 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,Z7022,Z2429,Z2429⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R Z4776 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u29 29),(R (R Z5679 u107 107) u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2659,(R Z7470 u108 108),Z2659,Z2659⟩,Z3776⟩⟩,⟨⟨⟨Z156,(R Z4223 u45 45),Z156,Z156⟩,⟨(R u84 Z947 84),(R Z5214 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1847 116),(R Z5847 u48 48),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z343 7),(R Z4443 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5384 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u102 102),Z6858,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3339⟩,⟨⟨Z551,(R (R Z4645 u45 45) u127 127),Z551,Z551⟩,⟨(R Z1365 u28 28),Z5494,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7154 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3564⟩,⟨⟨Z775,(R Z4798 u127 127),Z775,Z775⟩,⟨Z1649,Z5695,Z1649,Z1649⟩,⟨(R u116 Z2709 116),(R Z7591 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4844,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R Z5796 u48 48) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),(R Z7723 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4284 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5284 u107 107) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1923,Z6733,Z1923,Z1923⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z415 65),Z4494,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,Z5405,Z1202,Z1202⟩,⟨Z2191,Z6893,Z2191,Z2191⟩,Z3417⟩,⟨⟨(R Z596 u108 108),Z4682,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5597 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7271,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3971 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z4882 u45 45) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,(R (R Z5815 u107 107) u127 127),Z1779,Z1779⟩,⟨Z2834,(R Z7787 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R Z4311 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5315,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u78 Z477 78),(R Z4603 u107 107),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1228,Z5440,Z1228,Z1228⟩,⟨Z2332,(R Z6955 u108 108),Z2332,Z2332⟩,Z3470⟩,⟨⟨(R u78 Z689 78),Z4714,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5639,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u116 Z2642 116),Z7416,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z4901,Z915,Z915⟩,⟨Z1823,(R Z5832 u45 45),Z1823,Z1823⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z331 71),Z4360,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),(R Z5351 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6839 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3315 u127 127)⟩,⟨⟨Z519,(R Z4628 u45 45),Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5481 u45 45) u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7027 u108 108),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3524⟩,⟨⟨(R u71 Z733 71),Z4782,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,(R Z5683 u45 45),Z1585,Z1585⟩,⟨(R u116 Z2695 116),(R Z7526 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3784⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4231,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),Z5219,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1854 116),Z5853,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2924⟩,⟨⟨(R u71 Z363 71),Z4455,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5389 u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2081,(R Z6865 u108 108),Z2081,Z2081⟩,Z3353⟩,⟨⟨Z559,(R Z4654 u48 48),Z559,Z559⟩,⟨Z1375,Z5499,Z1375,Z1375⟩,⟨(R u57 Z2515 57),(R Z7198 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4807,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1655 u94 94),Z5699,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2713 116),(R Z7596 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,(R Z4830 u45 45),Z794,Z794⟩,⟨(R u1 Z1668 1),(R Z5704 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7623 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z186 84),Z4247,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1004 84),(R Z5251 u48 48),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1866 u108 108),Z5864,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z368 71),(R Z4466 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5394 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z6878 u108 108),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3373⟩,⟨⟨Z573,(R Z4662 u48 48),Z573,Z573⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨(R u121 Z2538 121),Z7224,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z4868 u45 45) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),(R Z5802 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2813 126),(R Z7743 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z287 78),Z4290,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1047 u29 29),(R Z5289 u45 45),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u38 Z1931 38),Z6749,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),Z4504,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R Z5411 u127 127),Z1210,Z1210⟩,⟨Z2204,Z6898,Z2204,Z2204⟩,Z3427⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4691 u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1434 84),(R Z5621 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2605,Z7282,Z2605,Z2605⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4001,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,Z4889,Z895,Z895⟩,⟨Z1790,(R (R Z5821 u45 45) u48 48),Z1790,Z1790⟩,⟨Z2840,(R Z7812 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z319 71),Z4324,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5323,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6808 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3231⟩,⟨⟨(R u106 (R u78 Z484 78) 106),(R Z4614 u107 107),(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u57 Z1245 57),Z5449,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6995 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3495⟩,⟨⟨Z705,Z4723,Z705,Z705⟩,⟨Z1559,(R (R Z5672 u45 45) u107 107),Z1559,Z1559⟩,⟨(R u116 Z2649 116),Z7437,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4191,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z5201 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,(R (R Z5837 u45 45) u127 127),Z1833,Z1833⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4424,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5358,Z1129,Z1129⟩,⟨(R u38 Z2046 38),(R (R Z6844 u28 28) u108 108),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3323⟩,⟨⟨(R Z543 u107 107),(R Z4638 u45 45),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5486 u45 45),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2489,Z7075,Z2489,Z2489⟩,Z3534⟩,⟨⟨(R u71 Z745 71),(R Z4791 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5688 u48 48),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7557 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z798 78),Z4834,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1692 65),(R (R (R Z5789 u45 45) u48 48) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2755,(R Z7674 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4255,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5255,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1909,Z5869,Z1909,Z1909⟩,(R u121 Z2961 121)⟩,⟨⟨Z387,(R Z4479 u107 107),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5398 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6886,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨Z580,(R Z4667 u48 48),Z580,Z580⟩,⟨Z1392,(R Z5590 u45 45),Z1392,Z1392⟩,⟨(R u121 Z2547 121),(R Z7252 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z4874 u107 107),Z859,Z859⟩,⟨(R u106 Z1758 106),(R Z5807 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2826,(R Z7751 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),Z4295,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1054 93),(R Z5294 u48 48),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6757,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,(R u121 Z3048 121)⟩,⟨⟨Z440,(R (R Z4589 u45 45) u107 107),Z440,Z440⟩,⟨(R u84 Z1219 84),Z5415,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2213,(R Z6913 u108 108),Z2213,Z2213⟩,Z3437⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4699,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1439,(R Z5626 u45 45),Z1439,Z1439⟩,⟨Z2632,(R Z7287 u108 108),Z2632,Z2632⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4014 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R Z4893 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u107 107),(R Z5825 u45 45),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2854,(R Z7829 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z324 71),(R Z4343 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5343 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z6814 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z499,(R (R Z4620 u107 107) u127 127),Z499,Z499⟩,⟨(R u121 Z1271 121),(R Z5453 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2420,Z7016,Z2420,Z2420⟩,Z3503⟩,⟨⟨(R u7 Z714 7),Z4768,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1571,(R Z5676 u107 107),Z1571,Z1571⟩,⟨Z2656,(R (R Z7449 u28 28) u108 108),Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4206,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5209,Z943,Z943⟩,⟨(R Z1843 u52 52),(R Z5844 u48 48),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u7 Z340 7),(R Z4439 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5362 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2073,Z6851,Z2073,Z2073⟩,Z3333⟩,⟨⟨Z547,(R Z4642 u45 45),Z547,Z547⟩,⟨Z1358,(R Z5490 u48 48),Z1358,Z1358⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7132 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3548⟩,⟨⟨(R u71 Z751 71),Z4795,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5692 u48 48) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2706 116),(R Z7588 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z803,(R Z4841 u45 45),Z803,Z803⟩,⟨(R u65 Z1700 65),(R (R Z5793 u45 45) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2767 u125 125),Z7713,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5279 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u102 102),Z6724,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R Z4486 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R (R Z5402 u48 48) u127 127),Z1191,Z1191⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6890,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3412⟩,⟨⟨Z593,Z4674,Z593,Z593⟩,⟨(R u84 Z1425 84),Z5594,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2560,Z7258,Z2560,Z2560⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3947 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z4879 u45 45),Z882,Z882⟩,⟨Z1768,(R Z5811 u107 107),Z1768,Z1768⟩,⟨Z2830,(R (R Z7765 u28 28) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z309 7),Z4304,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z6772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u106 Z470 106),(R Z4598 u107 107),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1224,(R Z5435 u45 45),Z1224,Z1224⟩,⟨Z2252,(R Z6936 u28 28),Z2252,Z2252⟩,Z3446⟩,⟨⟨(R u78 Z679 78),(R Z4706 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u93 Z1487 93),(R Z5630 u45 45),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2637 u52 52),(R Z7356 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R Z4897 u127 127),Z907,Z907⟩,⟨Z1819,(R Z5829 u45 45),Z1819,Z1819⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z5347,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6832,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3304 126)⟩,⟨⟨Z514,(R (R Z4624 u45 45) u48 48),Z514,Z514⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5476 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2431,(R Z7023 u108 108),Z2431,Z2431⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z4777 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),(R (R Z5680 u45 45) u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2665,(R Z7479 u108 108),Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4226 u48 48),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R Z5215 u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,(R Z5848 u48 48),Z1848,Z1848⟩,Z2920⟩,⟨⟨(R u7 Z344 7),Z4446,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5385 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u102 102),(R Z6859 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3341⟩,⟨⟨Z553,(R (R Z4648 u45 45) u127 127),Z553,Z553⟩,⟨Z1370,Z5495,Z1370,Z1370⟩,⟨Z2507,(R Z7163 u108 108),Z2507,Z2507⟩,Z3566⟩,⟨⟨(R Z779 u14 14),Z4801,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1652,Z5696,Z1652,Z1652⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7592 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4845,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z5797 u48 48) u107 107),Z1712,Z1712⟩,⟨(R u126 Z2800 126),(R Z7727 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,(R Z4285 u48 48),Z247,Z247⟩,⟨(R u84 Z1017 84),(R (R Z5285 u45 45) u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u38 Z1925 38),(R Z6738 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z421 65),Z4495,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5407 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,Z6894,Z2194,Z2194⟩,Z3418⟩,⟨⟨(R Z597 u108 108),Z4683,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1429 84),(R (R Z5617 u45 45) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7273,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z890 u20 20),(R Z4883 u48 48),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1782,(R (R Z5817 u45 45) u48 48),Z1782,Z1782⟩,⟨Z2836,(R Z7791 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),Z4319,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5318 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3115 116)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4604 u107 107),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1232,(R Z5445 u107 107),Z1232,Z1232⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,Z3471⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4715,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5643,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 Z2644 116),Z7418,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3727⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,⟨Z917,(R Z4903 u127 127),Z917,Z917⟩,⟨Z1825,(R Z5833 u45 45),Z1825,Z1825⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),(R Z5354 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R Z6840 u28 28),Z2030,Z2030⟩,Z3317⟩,⟨⟨Z522,(R Z4631 u45 45),Z522,Z522⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5482 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2451 u127 127),Z7038,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3527⟩,⟨⟨(R u71 Z736 71),Z4784,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1590 93),(R Z5684 u45 45),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7527 u28 28) u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3786⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4234,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5235,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1856 116),Z5855,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),Z4458,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R (R Z5390 u45 45) u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u102 102),Z6866,(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3355⟩,⟨⟨Z561,(R Z4655 u48 48),Z561,Z561⟩,⟨Z1377,Z5500,Z1377,Z1377⟩,⟨(R u57 Z2518 57),Z7208,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3574⟩,⟨⟨(R Z783 u48 48),Z4809,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1656 u94 94),Z5700,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2719,(R Z7608 u108 108),Z2719,Z2719⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30494 ok30494)
