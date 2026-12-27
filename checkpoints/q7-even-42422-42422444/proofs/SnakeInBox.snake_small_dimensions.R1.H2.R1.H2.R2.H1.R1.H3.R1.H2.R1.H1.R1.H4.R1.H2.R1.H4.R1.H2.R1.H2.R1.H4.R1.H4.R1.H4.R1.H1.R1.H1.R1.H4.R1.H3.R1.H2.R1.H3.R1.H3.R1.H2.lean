import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s36716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 13690830902) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053962173398212802) (lf 999900281473581064) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175145191)) (node (node (lf 352267) (lf 3457381) (lf 352267) (lf 352267)) (node (lf 15637880969) (lf 139654083887216) (lf 15637880969) (lf 15637880969)) (node (lf 15101206733) (lf 7231799298206673846292) (lf 15101206733) (lf 15101206733)) (lf 131407411994831)) (node (node (lf 10134659219) (lf 14227767307) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 9371972933313251541088) (lf 3691405347) (lf 3691405347)) (node (lf 990912328639266970) (lf 7453250302382673575962) (lf 990912328639266970) (lf 990912328639266970)) (lf 8121147447)) (node (node (lf 12416458905) (lf 1080989262411497483) (lf 12416458905) (lf 12416458905)) (node (lf 14295802051) (lf 1103509463195516966) (lf 14295802051) (lf 14295802051)) (node (lf 6913024035) (lf 8781695136252470034526) (lf 6913024035) (lf 6913024035)) (lf 3514795))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 126457528238156) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849485) (lf 6124985642184786214924) (lf 121509793849485) (lf 121509793849485)) (lf 1630363545429098570)) (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15771984035) (lf 1080990361923141686) (lf 15771984035) (lf 15771984035)) (node (lf 14698586323) (lf 7674593213570546450452) (lf 14698586323) (lf 14698586323)) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 16107044875) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819259547) (lf 134702523547656) (lf 12819259547) (lf 12819259547)) (node (lf 53332690034719) (lf 891813892027105312) (lf 53332690034719) (lf 53332690034719)) (lf 16712130745)) (node (node (lf 88521223397525) (lf 136349643374616) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687948871) (lf 134704134553680) (lf 56630687948871) (lf 56630687948871)) (lf 1603336999258325028) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 15301640278) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 7674521151578461880332) (lf 5302214727) (lf 5302214727)) (lf 1941739)) (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 9150666036628746534988) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 6493974572352735019030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419314385)) (node (node (lf 47832446984211) (lf 131948911968267) (lf 47832446984211) (lf 47832446984211)) (node (lf 139650795946142) (lf 1103509461987557396) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699612319) (lf 828759099599880230) (lf 140202699612319) (lf 140202699612319)) (lf 1720444884563509310)) (node (node (lf 2214846491) (lf 9371927857734559154200) (lf 2214846491) (lf 2214846491)) (node (lf 1908935) (lf 1103512764549021776) (lf 1908935) (lf 1908935)) (lf 131407277777095) (lf 3424537))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 131956428636256) (lf 15637733541) (lf 15637733541)) (node (lf 8781650092566125297862) (lf 7674611223571009454092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 61030076833839)) (node (node (lf 9731940489) (lf 10201653272) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1035951066443415638) (lf 12819226791) (lf 12819226791)) (node (lf 136354475966616) (lf 936849887629803542) (lf 136354475966616) (lf 136354475966616)) (lf 2007251)) (node (node (lf 1261025489527685140) (lf 123151745466379) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13624729795) (lf 1103490771094913056) (lf 13624729795) (lf 13624729795)) (node (lf 17248821471) (lf 999903583229689918) (lf 17248821471) (lf 17248821471)) (lf 17249067233)) (node (node (lf 14966579355) (lf 15033663584) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 7305586267904576503816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9076870067985174806694) (lf 3227941)))) (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 15033172022) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 8781505937789120135176) (lf 42336231399437) (lf 42336231399437)) (lf 136905372803301)) (node (node (lf 9887797105876965343236) (lf 3178857) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936279761125512) (lf 1144030862041055286) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123709085556881) (lf 8191029990041315360788) (lf 123709085556881) (lf 123709085556881)) (lf 140203773452495)) (node (node (lf 10403111059) (lf 14630469643) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 9150666050922397696102) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 936849887898239002) (lf 14832853197) (lf 14832853197)) (lf 7986798679)) (node (node (lf 1270064574955216906) (lf 1116978479696379928) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 14295867589) (lf 1103486374122078256) (lf 14295867589) (lf 14295867589)) (lf 15369789603) (lf 3211529))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 139651667968076) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 7010429357724455305228) (lf 130306155323533) (lf 130306155323533)) (lf 13355938164155175485482)) (node (node (lf 385035) (lf 3408241) (lf 385035) (lf 385035)) (node (lf 11476967565) (lf 8855392030659290234956) (lf 11476967565) (lf 11476967565)) (node (lf 14698569875) (lf 999900282278887444) (lf 14698569875) (lf 14698569875)) (lf 1657386792259289136)) (node (node (lf 117108525670533) (lf 17046757502) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752142490) (lf 1103492968507588616) (lf 12752142490) (lf 12752142490)) (node (lf 69825498701855) (lf 1071957877122252832) (lf 69825498701855) (lf 69825498701855)) (lf 9445854497302812360888)) (node (node (lf 121506572230805) (lf 8855355973274968883224) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 1103490773108179006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9003074083391570215076) (lf 3326223))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 16643981398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (lf 15906676941)) (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 1008922871206690900) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 7674566193072293806102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8892402629997261095088)) (node (node (lf 84023517546408279781031942) (lf 1008918473160097803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 401441) (lf 1103478675795738646) (lf 401441) (lf 401441)) (node (lf 9371954918371161129118) (lf 909828290939273254) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358756543)) (node (node (lf 2080595991) (lf 8855464059666025971736) (lf 2080595991) (lf 2080595991)) (node (lf 14027366537) (lf 5460866824533992112136) (lf 14027366537) (lf 14027366537)) (lf 131407143526599) (lf 3195163))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 128658162139236) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192781) (lf 909828289194442764) (lf 62128917192781) (lf 62128917192781)) (lf 110621361578709332299202606)) (node (node (lf 10805715081) (lf 1035911486239457304) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1117018059967332438) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 7674701301061115166742) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 2023603)) (node (node (lf 88520954929301) (lf 131950455947350) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 1103478676735262756) (lf 15235375299) (lf 15235375299)) (node (lf 15101304993) (lf 999907981276201030) (lf 15101304993) (lf 15101304993)) (lf 1157564758855909600)) (node (node (lf 8191210140627843104918) (lf 16107405424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416455883) (lf 6125039683181291503624) (lf 120410416455883) (lf 120410416455883)) (lf 66528037642343) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 16107044918) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 8560181037701221892104) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712016101)) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 1342097980609806346) (lf 1026940568519524406) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16174948497) (lf 7010483405318030360596) (lf 16174948497) (lf 16174948497)) (lf 8855513644349823500462)) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 9372063014101892137072) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 828752502127362080) (lf 15101304989) (lf 15101304989)) (lf 16712130791)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295801989) (lf 1103496269726875696) (lf 14295801989) (lf 14295801989)) (lf 15772442819) (lf 3326217))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 1315106069256880132) (lf 125358553464916) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854109071898132620) (lf 7674512144379207122956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 129207851638955)) (node (node (lf 647215) (lf 3506545) (lf 647215) (lf 647215)) (node (lf 15906152589) (lf 1080976068271849548) (lf 15906152589) (lf 15906152589)) (node (lf 186922681647172) (lf 7674728321559367811092) (lf 186922681647172) (lf 186922681647172)) (lf 141303419363561)) (node (node (lf 954846693886673028) (lf 116553870131211) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 1103512759717183496) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 8191291205416773091360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2007277)) (node (node (lf 121506840682637) (lf 981868287690981400) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035941177349128326) (lf 1103509465208782916) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 61029942616103) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 126458467762266) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 828750301761896460) (lf 14966989007) (lf 14966989007)) (lf 62129856929895)) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 9150666041026793046100) (lf 7449600047) (lf 7449600047)) (node (lf 1843413) (lf 8560027923010472411158) (lf 1843413) (lf 1843413)) (lf 974947)) (node (node (lf 83573018345606) (lf 116557292945492) (lf 83573018345606) (lf 83573018345606)) (node (lf 5033730115) (lf 1103509462121775126) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1071957877524906022) (lf 53332689952801) (lf 53332689952801)) (lf 140203773386943)) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 1908945) (lf 828743704423596040) (lf 1908945) (lf 1908945)) (lf 135805726941351) (lf 3326235))) (node (node (node (lf 1188963496369373188) (lf 3440993) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879620745) (lf 128658296356966) (lf 11879620745) (lf 11879620745)) (node (lf 12396716465226540220432) (lf 7453340366678639755276) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192090831)) (node (node (lf 14027071633) (lf 1277963) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 8412724223781565628506) (lf 1450159) (lf 1450159)) (node (lf 122610379350171) (lf 7453367393773962166294) (lf 122610379350171) (lf 122610379350171)) (lf 1108019663920054450)) (node (node (lf 101715631349911) (lf 1026940568519524363) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042086981) (lf 1103496268921569316) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821409) (lf 999913478834339920) (lf 17248821409) (lf 17248821409)) (lf 3227907)) (node (node (lf 2214797329) (lf 126454307012662) (lf 2214797329) (lf 2214797329)) (node (lf 129207314784459) (lf 7674566185375712411656) (lf 129207314784459) (lf 129207314784459)) (lf 1621361844068098150) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 13690912844) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323595) (lf 5534689831825006821388) (lf 130306155323595) (lf 130306155323595)) (lf 1974505)) (node (node (lf 10537246853) (lf 3457387) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 1144037459110920246) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 8560009907512451268628) (lf 5839167571) (lf 5839167571)) (lf 1974385)) (node (node (lf 46730922074117) (lf 15704342535) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503480342) (lf 1103469878763061256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8265136760400524181660) (lf 7305703374689027883040) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 206716307161192)) (node (node (lf 10671579283) (lf 125354526933016) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311429) (lf 134702926594110) (lf 125907840311429) (lf 125907840311429)) (lf 57731139264581) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 136353669906516) (lf 15369281699) (lf 15369281699)) (node (lf 5436465227) (lf 5682272791614206427148) (lf 5436465227) (lf 5436465227)) (lf 1062978719843958954)) (node (node (lf 1433745) (lf 3506547) (lf 1433745) (lf 1433745)) (node (lf 129753781928076) (lf 8855464088253328293964) (lf 129753781928076) (lf 129753781928076)) (node (lf 186922681532436) (lf 8560226080294565445652) (lf 186922681532436) (lf 186922681532436)) (lf 141303419363505)) (node (node (lf 47830433718291) (lf 123151745204235) (lf 47830433718291) (lf 47830433718291)) (node (lf 69823216672799) (lf 1103509461450686476) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195679) (lf 828753601907441700) (lf 123710025195679) (lf 123710025195679)) (lf 2089087)) (node (node (lf 990879889489084556) (lf 1116976278525362200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277897) (lf 1103512763877933126) (lf 13356277897) (lf 13356277897)) (lf 108203214782563847118798886) (lf 3277079))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 139652607492186) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 8191102043237306908684) (lf 16040714443) (lf 16040714443)) (lf 62129856897071)) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1035947767908483158) (lf 16040468655) (lf 16040468655)) (node (lf 1745049) (lf 828755799991205910) (lf 1745049) (lf 1745049)) (lf 679987)) (node (node (lf 18143619768341) (lf 1026937269984591883) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 1103472079396962336) (lf 13356277955) (lf 13356277955)) (node (lf 193520556703776) (lf 8781650069469870669862) (lf 193520556703776) (lf 193520556703776)) (lf 1153061708313116862)) (node (node (lf 12819112095) (lf 13691486284) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 5903633718300100444168) (lf 1663051) (lf 1663051)) (lf 9076870068535266394278) (lf 3277089))) (node (node (node (lf 1187977) (lf 3539297) (lf 1187977) (lf 1187977)) (node (lf 15637717129) (lf 131957099724906) (lf 15637717129) (lf 15637717129)) (node (lf 123709085573325) (lf 8781650055176219508748) (lf 123709085573325) (lf 123709085573325)) (lf 132507192058031)) (node (node (lf 1543675923) (lf 13690830855) (lf 1543675923) (lf 1543675923)) (node (lf 1974449) (lf 9371972930014716657754) (lf 1974449) (lf 1974449)) (node (lf 122610245001371) (lf 8560226081394077073430) (lf 122610245001371) (lf 122610245001371)) (lf 2023543)) (node (node (lf 10805780629) (lf 1026943867054456843) (lf 10805780629) (lf 10805780629)) (node (lf 11953940561512599404548) (lf 1103478676869480486) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 7674728344649111994430) (lf 6913040483) (lf 6913040483)) (lf 3326211)) (node (node (lf 88521357631641) (lf 1026943870812586080) (lf 88521357631641) (lf 88521357631641)) (node (lf 981897982156300482) (lf 8191102041038283653128) (lf 981897982156300482) (lf 981897982156300482)) (lf 15638257893) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 90117) (lf 90117)) (node (lf 725166411895472272) (lf 14227767350) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1679437) (lf 1044936277747367944) (lf 1679437) (lf 1679437)) (lf 16712016103)) (node (node (lf 614411) (lf 3506533) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 139654620758136) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16174948557) (lf 7305586274501646270484) (lf 16174948557) (lf 16174948557)) (lf 131407411994799)) (node (node (lf 10403094675) (lf 1106006) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 9372063005305799114848) (lf 3691405331) (lf 3691405331)) (node (lf 999919527894007962) (lf 7674611231267590848538) (lf 999919527894007962) (lf 999919527894007962)) (lf 8523800679)) (node (node (lf 6789122479188201341064) (lf 1080992560946429963) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369543875) (lf 1103512761730449446) (lf 15369543875) (lf 15369543875)) (lf 15504023779) (lf 3547567))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 128656551526476) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 6272559594774731063308) (lf 130305886871693) (lf 130305886871693)) (lf 1630363545429098538)) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 11879669925) (lf 1144040757645852726) (lf 11879669925) (lf 11879669925)) (node (lf 14295916739) (lf 7674611227969055965204) (lf 14295916739) (lf 14295916739)) (lf 1657386792662138960)) (node (node (lf 117108525670547) (lf 16643981319) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819194011) (lf 1103486371437723656) (lf 12819194011) (lf 12819194011)) (node (lf 53332690001999) (lf 936849888300892192) (lf 53332690001999) (lf 53332690001999)) (lf 17249018089)) (node (node (lf 88521223397517) (lf 139648178307096) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027664488512300269574) (lf 134705074077790) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9003074085041039229124) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 15435874390) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (lf 16175177957)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 9372026965513663807564) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 828750302432985110) (lf 47834326425623) (lf 47834326425623)) (lf 141303419117745)) (node (node (lf 47832447049751) (lf 136348502523958) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 1103469879702585366) (lf 516145) (lf 516145)) (node (lf 1144037465621479630) (lf 855785095410728998) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 141304358953183)) (node (node (lf 2214846487) (lf 9150593950447406153752) (lf 2214846487) (lf 2214846487)) (node (lf 1630345) (lf 1103509466953613406) (lf 1630345) (lf 1630345)) (lf 131407277777063) (lf 3490073))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 136354475212896) (lf 12416589991) (lf 12416589991)) (node (lf 1712209) (lf 8191120057635816423436) (lf 1712209) (lf 1712209)) (lf 110621361578709332567834702)) (node (node (lf 10805715085) (lf 10200743947) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1117015860944044118) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 999900282413105174) (lf 1794139) (lf 1794139)) (lf 2007219)) (node (node (lf 1261021641035644936) (lf 125353386082390) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161600707) (lf 1103496268653133856) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 936856486981271620) (lf 15101321377) (lf 15101321377)) (lf 17249018097)) (node (node (lf 12819095703) (lf 15302099044) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385855918090) (lf 7674521149379438624776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1908841) (lf 3309861)))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 15301640246) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 7453367386077380771848) (lf 44535388872717) (lf 44535388872717)) (lf 16175145189)) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936280432230536) (lf 123151745466422) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 132505178579089) (lf 8559964871516177481748) (lf 132505178579089) (lf 132505178579089)) (lf 140203773452463)) (node (node (lf 12013723795) (lf 15033171975) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 9372063008604333998182) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853149) (lf 1044936278955327514) (lf 14832853149) (lf 14832853149)) (lf 7986798647)) (node (node (lf 10404368998033136959498) (lf 1144000077460652056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369609413) (lf 1103489672657010736) (lf 15369609413) (lf 15369609413)) (lf 15772475619) (lf 3227913))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 14227783764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 7231790286609372577804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131407546245323)) (node (node (lf 385031) (lf 3441009) (lf 385031) (lf 385031)) (node (lf 15906201741) (lf 9150539935839179931724) (lf 15906201741) (lf 15906201741)) (node (lf 981901281160872082) (lf 7674701299961603538964) (lf 981901281160872082) (lf 981901281160872082)) (lf 132507192107241)) (node (node (lf 702645114753925252) (lf 17046683659) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12752076954) (lf 1103496267042521096) (lf 12752076954) (lf 12752076954)) (node (lf 52232909938767) (lf 7674701306558673305632) (lf 52232909938767) (lf 52232909938767)) (lf 2105589)) (node (node (lf 121506572230797) (lf 9150503878454858579992) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893165251) (lf 1103503967247908926) (lf 13893165251) (lf 13893165251)) (lf 9003074085041038983332) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 17046683734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 8191048000041778364428) (lf 7449862223) (lf 7449862223)) (lf 1941733)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1117009263874195540) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 8191075027137100775446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445818464107209818288)) (node (node (lf 87421443301523) (lf 1053954470104891403) (lf 87421443301523) (lf 87421443301523)) (node (lf 175926021586976) (lf 134702523662358) (lf 175926021586976) (lf 175926021586976)) (node (lf 1144037465621381278) (lf 936849888703545382) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 140204310388959)) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 1908933) (lf 7231754255613330292744) (lf 1908933) (lf 1908933)) (lf 131407143526567) (lf 3244315))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 131956697071716) (lf 15637880999) (lf 15637880999)) (node (lf 62127843418129) (lf 936849886958714892) (lf 62127843418129) (lf 62127843418129)) (lf 110621361574202983892762670)) (node (node (lf 11879456905) (lf 1143997877296545816) (lf 11879456905) (lf 11879456905)) (node (lf 7583703087) (lf 1144039658134208598) (lf 7583703087) (lf 7583703087)) (node (lf 1558297154224209946) (lf 8560145016600784257046) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1859795)) (node (node (lf 84122774184073) (lf 131948912230411) (lf 84122774184073) (lf 84122774184073)) (node (lf 8338874188302428700867) (lf 134702523777060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1071965575314260038) (lf 123709890896033) (lf 123709890896033)) (lf 3162371)) (node (node (lf 1318945) (lf 16644276344) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 828750301493461000) (lf 129206509478091) (lf 129206509478091)) (lf 66528037642341) (lf 3227943)))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 16643981366) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 7674755336560062316552) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1908965)) (node (node (lf 10537279629) (lf 3359083) (lf 10537279629) (lf 10537279629)) (node (lf 10994736874783047434250) (lf 1035947767908483126) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353681) (lf 7453205263087864905748) (lf 132506252353681) (lf 132506252353681)) (lf 9372026984762365821102)) (node (node (lf 7748434236364146507923) (lf 15301640203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 1103458883646619656) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832804045) (lf 828753601639006240) (lf 14832804045) (lf 14832804045)) (lf 17114783975)) (node (node (lf 10537361555) (lf 10201251864) (lf 10537361555) (lf 10537361555)) (node (lf 15369543813) (lf 1103503966308384816) (lf 15369543813) (lf 15369543813)) (lf 15772442787) (lf 3178765))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 126458065109076) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854107422429315212) (lf 8191020978444014092300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1071986469458690250)) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768433094796) (lf 1117004865827684428) (lf 96768433094796) (lf 96768433094796)) (node (lf 186922681647124) (lf 7674737328758622568468) (lf 186922681647124) (lf 186922681647124)) (lf 132507192074449)) (node (node (lf 954848892909928580) (lf 9060401206) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309039) (lf 1103463281961631756) (lf 4228309039) (lf 4228309039)) (node (lf 105785658228184424395685918) (lf 8560226086891635212320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2007261)) (node (node (lf 121506572181645) (lf 1008889885857857560) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382981) (lf 1103496271203270726) (lf 14027382981) (lf 14027382981)) (lf 57731273252903) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 128657491050586) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 7453205258689818394636) (lf 16040730831) (lf 16040730831)) (lf 69826572574827)) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9372062998708729348180) (lf 11879702699) (lf 11879702699)) (node (lf 16711950549) (lf 828753600967917590) (lf 16711950549) (lf 16711950549)) (lf 974931)) (node (node (lf 86871620378758) (lf 116554004594699) (lf 86871620378758) (lf 86871620378758)) (node (lf 5570601027) (lf 134702523695130) (lf 5570601027) (lf 5570601027)) (node (lf 193520556818512) (lf 7674701309857208188966) (lf 193520556818512) (lf 193520556818512)) (lf 1153061708850118878)) (node (node (lf 6375858207) (lf 9372026936926361485336) (lf 6375858207) (lf 6375858207)) (node (lf 1712265) (lf 7010429355525432049672) (lf 1712265) (lf 1712265)) (lf 131407143297191) (lf 3178785))) (node (node (node (lf 1188963496839159814) (lf 3473761) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637815461) (lf 131956831289446) (lf 15637815461) (lf 15637815461)) (node (lf 12396716473473078771728) (lf 8191246158425383026700) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192090799)) (node (node (lf 14027202705) (lf 10470088758) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 8486511200076538052698) (lf 16174686383) (lf 16174686383)) (node (lf 121510733373595) (lf 7674728322658879438870) (lf 121510733373595) (lf 121510733373595)) (lf 2040053)) (node (node (lf 10805780631) (lf 1053962166686400523) (lf 10805780631) (lf 10805780631)) (node (lf 46734412128261) (lf 1103503965503078436) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345375905) (lf 1044949475108126800) (lf 141302345375905) (lf 141302345375905)) (lf 3252619)) (node (node (lf 6509830169) (lf 125354795368534) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439491) (lf 8191075019440519381000) (lf 120410416439491) (lf 120410416439491)) (lf 1621361844068098148) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 119860458373196) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 5682263784414951669772) (lf 114912724082829) (lf 114912724082829)) (lf 2040041)) (node (node (lf 112710479093893) (lf 3506539) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400995) (lf 1035953265466703926) (lf 1400995) (lf 1400995)) (node (lf 6107603027) (lf 8781370836397368541204) (lf 6107603027) (lf 6107603027)) (lf 62129856913489)) (node (node (lf 1243006692703223812) (lf 15704580202) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 1103472077786349576) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 8191147090228696973344) (lf 1826911) (lf 1826911)) (lf 206716307161192)) (node (node (lf 14698143899) (lf 126454038577176) (lf 14698143899) (lf 14698143899)) (node (lf 8412670172895966150788) (lf 134703329247300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731139018789) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 1351813) (lf 139652204838996) (lf 1351813) (lf 1351813)) (node (lf 5436465223) (lf 828744804203675660) (lf 5436465223) (lf 5436465223)) (lf 16175177963)) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 129754184581260) (lf 9150611993433217990732) (lf 129754184581260) (lf 129754184581260)) (node (lf 14295916693) (lf 8781587009179482718228) (lf 14295916693) (lf 14295916693)) (lf 132507191877809)) (node (node (lf 30238650343447) (lf 125351036895243) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732696719070564040734) (lf 1103478675661520916) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 7674701308757696561188) (lf 140202833862863) (lf 140202833862863)) (lf 69826438225983)) (node (node (lf 990878240020267148) (lf 1143997876692238360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712327) (lf 1103496271471706186) (lf 1712327) (lf 1712327)) (lf 131407277777123) (lf 3293463))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 125359358771296) (lf 11879637157) (lf 11879637157)) (node (lf 14966972615) (lf 828755799320117260) (lf 14966972615) (lf 14966972615)) (lf 69826572574767)) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1080983764853276758) (lf 11745452199) (lf 11745452199)) (node (lf 2040033) (lf 7674638250666331865110) (lf 2040033) (lf 2040033)) (lf 1666396739890462770)) (node (node (lf 13745439023113) (lf 1035944471588290644) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1103473178908606496) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 8781505959779352690736) (lf 15101321437) (lf 15101321437)) (lf 1148553160883421374)) (node (node (lf 14966595743) (lf 14228357204) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 6124994647185017716744) (lf 58829979623499) (lf 58829979623499)) (lf 8781695141208057757862) (lf 3326241))) (node (node (node (lf 1253513) (lf 3375461) (lf 1253513) (lf 1253513)) (node (lf 12416589961) (lf 136355146301546) (lf 12416589961) (lf 12416589961)) (node (lf 132505178595533) (lf 6124994653782087483412) (lf 132505178595533) (lf 132505178595533)) (lf 140203907735759)) (node (node (lf 1812111379) (lf 13691314252) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 9150666044325327929434) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253867210) (lf 6272613645666841002010) (lf 999920078253867210) (lf 999920078253867210)) (lf 8523817079)) (node (node (lf 10268876937) (lf 1053965465221333003) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 134702523793446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181475939) (lf 8191291221909447508030) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 123705863954589) (lf 1117015863360159840) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053955576194228418) (lf 855785093397463048) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15638257893) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 8264866511433774596240) (lf 704566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535388921925) (lf 1071957875511640072) (lf 44535388921925) (lf 44535388921925)) (lf 16712016103)) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230564) (lf 954875276826345526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027432081) (lf 7453160227091591118868) (lf 14027432081) (lf 14027432081)) (lf 140203773485263)) (node (node (lf 12013707411) (lf 704523) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 9150666049822886068324) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 8191120065332397817882) (lf 15101305051) (lf 15101305051)) (lf 8523800663)) (node (node (lf 1269787) (lf 1144046255204073483) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1103509463463952426) (lf 117111747289283) (lf 117111747289283)) (lf 15772459235) (lf 3383707))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 131955086458956) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 6493920523659648335884) (lf 114912724033677) (lf 114912724033677)) (lf 1630363545428901930)) (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (node (lf 11879669901) (lf 1144050653250650166) (lf 11879669901) (lf 11879669901)) (node (lf 14295916691) (lf 7674638249566820237332) (lf 14295916691) (lf 14295916691)) (lf 1657386792662138928)) (node (node (lf 86321931657349) (lf 16644104312) (lf 86321931657349) (lf 86321931657349)) (node (lf 12013887643) (lf 1103489669972656136) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701911) (lf 999900283084193824) (lf 69825498701911) (lf 69825498701911)) (lf 17249018041)) (node (node (lf 121506840682651) (lf 8412634115505134338072) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027736546106338197510) (lf 134705745166440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9003074085041039229092) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 15704342614) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 7010456379322219577356) (lf 7449731147) (lf 7449731147)) (lf 16175177933)) (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 9372062994310682837068) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 7010483406417541988374) (lf 52232641372183) (lf 52232641372183)) (lf 9445818464107210014928)) (node (node (lf 84022336846697872777953286) (lf 112159246434380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516129) (lf 1103473178237517846) (lf 516129) (lf 516129)) (node (lf 1008928926708908190) (lf 882806693175001126) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 141304358887647)) (node (node (lf 4228128799) (lf 9371954879332323426328) (lf 4228128799) (lf 4228128799)) (node (lf 1712325) (lf 1103512765488545886) (lf 1712325) (lf 1712325)) (lf 135805324288199) (lf 3522841))) (node (node (node (lf 1368199) (lf 3244383) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 139653010145376) (lf 11879637129) (lf 11879637129)) (node (lf 62127843434573) (lf 8781415867995595816972) (lf 62127843434573) (lf 62127843434573)) (lf 110621361578709332567834670)) (node (node (lf 11879456909) (lf 83571943850008) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1035953265466703958) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1044936278686892054) (lf 52232909840411) (lf 52232909840411)) (lf 2023651)) (node (node (lf 1261025489527685128) (lf 126452897726550) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15235342531) (lf 1103503965234642976) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 999906881764573252) (lf 141302345490641) (lf 141302345490641)) (lf 17249018081)) (node (node (lf 14966579351) (lf 15436316774) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 8191029983444245594120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454243941) (lf 3326245)))) (node (node (node (node (lf 286731) (lf 3244351) (lf 286731) (lf 286731)) (node (lf 1008894837687255184) (lf 15435874358) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1495239061920104516) (lf 7674728314962298044424) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175145189)) (node (node (lf 1207006482650996746) (lf 3228009) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1044936280432214152) (lf 126450683002934) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16175079633) (lf 7674539170375017906196) (lf 16175079633) (lf 16175079633)) (lf 9372026984762366017742)) (node (node (lf 14161207443) (lf 15033491552) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 9150666053121420951658) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 7674701303260138422298) (lf 15101305045) (lf 15101305045)) (lf 7986667575)) (node (node (lf 87421711769747) (lf 10200989720) (lf 87421711769747) (lf 87421711769747)) (node (lf 13758931077) (lf 1103490772168654896) (lf 13758931077) (lf 13758931077)) (lf 15504007363) (lf 3260681))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 7305577262904345001996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131407411962059)) (node (node (lf 385055) (lf 3457393) (lf 385055) (lf 385055)) (node (lf 11879620749) (lf 9371900864724097204300) (lf 11879620749) (lf 11879620749)) (node (lf 1744981) (lf 8191210134026410508308) (lf 1744981) (lf 1744981)) (lf 132507192107217)) (node (node (lf 7822122132367603810436) (lf 112155286749195) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11946770586) (lf 1103503963624030216) (lf 11946770586) (lf 11946770586)) (node (lf 69825364451415) (lf 8560145022098342395936) (lf 69825364451415) (lf 69825364451415)) (lf 2105581)) (node (node (lf 88521223348365) (lf 8486457120597125791768) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503777987) (lf 1103509464806129726) (lf 15503777987) (lf 15503777987)) (lf 1892455) (lf 3195157))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 123159932829786) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448523) (lf 8781343810401557757964) (lf 14027448523) (lf 14027448523)) (lf 1941709)) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8265123246295321624660) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 8560009908611962896406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9445818464106941382832)) (node (node (lf 711652314142883974) (lf 1080976068271767563) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1597507) (lf 1103490770423824406) (lf 1597507) (lf 1597507)) (node (lf 1144036915530023070) (lf 999900283486847014) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 140204310388927)) (node (node (lf 6375596059) (lf 9371981900930087698456) (lf 6375596059) (lf 6375596059)) (node (lf 1613961) (lf 7453115184498247565320) (lf 1613961) (lf 1613961)) (lf 127008828350631) (lf 3277083))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 136354743648356) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192721) (lf 999900281742016524) (lf 62128917192721) (lf 62128917192721)) (lf 132507192090855)) (node (node (lf 14026940553) (lf 1277959) (lf 14026940553) (lf 14026940553)) (node (lf 7583703057) (lf 1080990361923141718) (lf 7583703057) (lf 7583703057)) (node (lf 1558295504352788506) (lf 8781505945485701529622) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1859763)) (node (node (lf 10268893333) (lf 139646433148939) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 1103489671851704356) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 936859785516154954) (lf 17248821457) (lf 17248821457)) (lf 3187075)) (node (node (lf 2214846489) (lf 17046929534) (lf 2214846489) (lf 2214846489)) (node (lf 120410282221763) (lf 7010483398720960593928) (lf 120410282221763) (lf 120410282221763)) (lf 1621357445551800420) (lf 3260711)))) (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 17046683702) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 8191291192222633558024) (lf 114912724082885) (lf 114912724082885)) (lf 16712081641)) (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736874783047434250) (lf 1026943867054456886) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8855446076609906966672) (lf 7674566191972782178324) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9372026984762097385646)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1103463281693196296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 7674593220167616217120) (lf 14832803997) (lf 14832803997)) (lf 139654621749478)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377247941) (lf 1103509463866605616) (lf 125908377247941) (lf 125908377247941)) (lf 8634112179769926238370) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 128657088397396) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898083468) (lf 8559955859918876213260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1071986469458690218)) (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 129754184630436) (lf 9150593979034708475980) (lf 129754184630436) (lf 129754184630436)) (node (lf 1531270608053633044) (lf 7674755343157132083220) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 132507192074417)) (node (node (lf 954848893111279748) (lf 119855827861558) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4228309023) (lf 1103478675124649996) (lf 4228309023) (lf 4228309023)) (node (lf 105785658223678075989245982) (lf 8781650066171335786528) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 1941725)) (node (node (lf 720662262378037388) (lf 1026904284635775000) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630405) (lf 1103503967784779846) (lf 1630405) (lf 1630405)) (lf 61029808136231) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 131956025983066) (lf 15503515811) (lf 15503515811)) (node (lf 13893198023) (lf 8560009903114404757516) (lf 13893198023) (lf 13893198023)) (lf 69826572574823)) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 1008926169741606998) (lf 11879702695) (lf 11879702695)) (node (lf 15101239449) (lf 7231871356900223533078) (lf 15101239449) (lf 15101239449)) (lf 974899)) (node (node (lf 86871553228934) (lf 981901273039798283) (lf 86871553228934) (lf 86871553228934)) (node (lf 6644342851) (lf 1103490770692259866) (lf 6644342851) (lf 6644342851)) (node (lf 193520556818464) (lf 8191246172719034187814) (lf 193520556818464) (lf 193520556818464)) (lf 1153061708850118846)) (node (node (lf 10805829787) (lf 9372062965723380514840) (lf 10805829787) (lf 10805829787)) (node (lf 1908873) (lf 7674512142180183867400) (lf 1908873) (lf 1908873)) (lf 135805189808295) (lf 3211553))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 136354877866086) (lf 12416491657) (lf 12416491657)) (node (lf 12396716473473078755344) (lf 8191264172823892541452) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140203907735783)) (node (node (lf 7674638256168252833928) (lf 1105974) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 9150593986731289870426) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066955) (lf 7674755344256643710998) (lf 122610245066955) (lf 122610245066955)) (lf 2007269)) (node (node (lf 10268893321) (lf 1080983764853276683) (lf 10268893321) (lf 10268893321)) (node (lf 55531042021381) (lf 1103509463061299236) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005126304) (lf 1071971072872398928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260675)) (node (node (lf 6509830161) (lf 1026940572277702746) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 8560009900915381501960) (lf 129207314800843) (lf 129207314800843)) (lf 132506789404901) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 123158993305676) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 5903624713299868942348) (lf 121509793849541) (lf 121509793849541)) (lf 1925227)) (node (node (lf 13758472325) (lf 3162479) (lf 13758472325) (lf 13758472325)) (node (lf 15771984035) (lf 1080989262411497526) (lf 15771984035) (lf 15771984035)) (node (lf 6107619411) (lf 7674584206371291693076) (lf 6107619411) (lf 6107619411)) (lf 62129856913457)) (node (node (lf 10182981044251920580612) (lf 15704342539) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16644513944) (lf 1103473177297993736) (lf 16644513944) (lf 16644513944)) (node (lf 53332690034775) (lf 855785095008075808) (lf 53332690034775) (lf 53332690034775)) (lf 25233924214)) (node (node (lf 14698111123) (lf 128653061865496) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 134703463465030) (lf 1630279) (lf 1630279)) (lf 1603338648727339076) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 1876133) (lf 14630469718) (lf 1876133) (lf 1876133)) (node (lf 6376005711) (lf 7231799293808627335180) (lf 6376005711) (lf 6376005711)) (lf 15906726117)) (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8855473095452583051340) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 828747003898052630) (lf 14832803989) (lf 14832803989)) (lf 132507057856721)) (node (node (lf 47830836387863) (lf 126452897726518) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 134702523645972) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 8781505953182282924068) (lf 140202833862815) (lf 140202833862815)) (lf 1720444884563640414)) (node (node (lf 990879889489035404) (lf 8265123213309972791320) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15638077639) (lf 1103509465611436106) (lf 15638077639) (lf 15638077639)) (lf 128108608643271) (lf 3326231))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 126458870415456) (lf 12416508069) (lf 12416508069)) (node (lf 16040714439) (lf 7010528436916257636364) (lf 16040714439) (lf 16040714439)) (lf 69826438324327)) (node (node (lf 5436088337) (lf 1105931) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1117012562409111638) (lf 12819226795) (lf 12819226795)) (node (lf 1843353) (lf 855785094336987158) (lf 1843353) (lf 1843353)) (lf 2023669)) (node (node (lf 18143619768329) (lf 1080980466318344203) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 1103478676466827296) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 7674737344151785357360) (lf 123710025212113) (lf 123710025212113)) (lf 17249067257)) (node (node (lf 10671579287) (lf 1278038) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 828744803935240200) (lf 58829979639883) (lf 58829979639883)) (lf 9076843046387410583718) (lf 3178789))) (node (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 15637881009) (lf 139653681234026) (lf 15637881009) (lf 15637881009)) (node (lf 15101206735) (lf 828744804740546580) (lf 15101206735) (lf 15101206735)) (lf 140203907735727)) (node (node (lf 1812127763) (lf 13690830859) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 9372063002007264231514) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253867162) (lf 7453205266386399789082) (lf 999920078253867162) (lf 999920078253867162)) (lf 8121147495)) (node (node (lf 12416393365) (lf 1080987063388209163) (lf 12416393365) (lf 12416393365)) (node (lf 11953940565911115702276) (lf 1103490771497566246) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6778806307) (lf 8560289158177139441734) (lf 6778806307) (lf 6778806307)) (lf 3449251)) (node (node (lf 88521223381137) (lf 1144037461124431968) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053962173398221003) (lf 891813890416492552) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136905372803303) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 1008894837821505688) (lf 14630469686) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535388921869) (lf 7674701293364533772296) (lf 44535388921869) (lf 44535388921869)) (lf 1908967)) (node (node (lf 1206973497100812292) (lf 3457383) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044931881714614408) (lf 1117004865827602486) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 132506252353741) (lf 7674521155976508391444) (lf 132506252353741) (lf 132506252353741)) (lf 140203773485231)) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 9150639029324633423974) (lf 1466515) (lf 1466515)) (node (lf 14832853205) (lf 7453277323980437848090) (lf 14832853205) (lf 14832853205)) (lf 8523800631)) (node (node (lf 1270031589404983306) (lf 10470227992) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125907840311491) (lf 134702523875376) (lf 125907840311491) (lf 125907840311491)) (lf 15369789635) (lf 3178761))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 136353133035596) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301325) (lf 828743704692031500) (lf 121510062301325) (lf 121510062301325)) (lf 1630361895557480490)) (node (node (lf 647185) (lf 3375473) (lf 647185) (lf 647185)) (node (lf 15906250923) (lf 8486457149184428113996) (lf 15906250923) (lf 15906250923)) (node (lf 14698569923) (lf 936849887495585812) (lf 14698569923) (lf 14698569923)) (lf 1657386792661942320)) (node (node (lf 117108525703317) (lf 16643981323) (lf 117108525703317) (lf 117108525703317)) (node (lf 12752142506) (lf 1103490769484300296) (lf 12752142506) (lf 12752142506)) (node (lf 53332690001951) (lf 1044936279357980704) (lf 53332690001951) (lf 53332690001951)) (lf 16712016057)) (node (node (lf 86322065875085) (lf 8486421091800106762264) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 134706147819630) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9003056068993060733092) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 16107044950) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (lf 1974509)) (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 981901273039814740) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 7305631311597431685142) (lf 65426780905495) (lf 65426780905495)) (lf 9445818464107210014896)) (node (node (lf 84023517438318590189256710) (lf 981896874993221643) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259873) (lf 1103475377260806166) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465621479582) (lf 891813892429758502) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358887615)) (node (node (lf 6375612447) (lf 8486529178191163850776) (lf 6375612447) (lf 6375612447)) (node (lf 15638077637) (lf 1103512766159634536) (lf 15638077637) (lf 15638077637)) (lf 128108608413863) (lf 3162395))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 15637815463) (lf 126459138850916) (lf 15637815463) (lf 15637815463)) (node (lf 62128917192783) (lf 7453277316283856453644) (lf 62128917192783) (lf 62128917192783)) (lf 110620845065368920025317422)) (node (node (lf 14026940557) (lf 954846692946640920) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 1080989262411497558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224275530) (lf 1071957876451164182) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2023635)) (node (node (lf 1261025489527668744) (lf 128649974693899) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161633475) (lf 1103509462792863776) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 936857586492899398) (lf 123710025113761) (lf 123710025113761)) (lf 17248952545)) (node (node (lf 14966841503) (lf 15704752234) (lf 14966841503) (lf 14966841503)) (node (lf 113813212455107) (lf 8559964864919107715080) (lf 113813212455107) (lf 113813212455107)) (lf 66527500755045) (lf 3162407)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 15704342582) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 8560172030501967134728) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712016101)) (node (node (lf 9731940485) (lf 3309929) (lf 9731940485) (lf 9731940485)) (node (lf 1400875) (lf 131948912230454) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 828750302298767380) (lf 15101206673) (lf 15101206673)) (lf 9372026984762366017710)) (node (node (lf 12013756563) (lf 15033171979) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9372063010803357253738) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 8191291202118238208026) (lf 15101305037) (lf 15101305037)) (lf 17114800375)) (node (node (lf 10671595675) (lf 112160387203096) (lf 10671595675) (lf 10671595675)) (node (lf 15369674949) (lf 1103492971191943216) (lf 15369674949) (lf 15369674949)) (lf 15504007331) (lf 3293449))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 160531180961796) (lf 123159530176596) (lf 160531180961796) (lf 160531180961796)) (node (lf 8707800064226900869260) (lf 7453151215494289850380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131407411765419)) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 15906250893) (lf 1035940071327055948) (lf 15906250893) (lf 15906250893)) (node (lf 46734814781461) (lf 7453367392674450538516) (lf 46734814781461) (lf 46734814781461)) (lf 132507192107185)) (node (node (lf 954848893111279762) (lf 116557292929078) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 104465551409306) (lf 1103509461182251016) (lf 104465551409306) (lf 104465551409306)) (node (lf 105784551419033653416149022) (lf 8781505950983259668512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2105565)) (node (node (lf 121506840682645) (lf 8855392002071987912728) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503843527) (lf 1103503967650562116) (lf 15503843527) (lf 15503843527)) (lf 61029942616135) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 125358956118106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 6272613637970259607564) (lf 14027448519) (lf 14027448519)) (lf 1957999)) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 8781370837496880168982) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445818463007429755056)) (node (node (lf 711652314142883974) (lf 1144026463994478603) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4765294659) (lf 1103503964563554326) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1044936279760633894) (lf 1843297) (lf 1843297)) (lf 140204310257855)) (node (node (lf 4228112407) (lf 9150638986443679940632) (lf 4228112407) (lf 4228112407)) (node (lf 15637979273) (lf 7674476113383164837896) (lf 15637979273) (lf 15637979273)) (lf 135805726941383) (lf 3293467))) (node (node (node (lf 1188959098322862084) (lf 3408225) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 139653278580836) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502292496) (lf 1044936278015803404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 140203907735787)) (node (node (lf 11879587985) (lf 1278087) (lf 11879587985) (lf 11879587985)) (node (lf 1369155862660497424) (lf 1144050653250650198) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610379350219) (lf 7305793441184017317910) (lf 122610379350219) (lf 122610379350219)) (lf 1728691)) (node (node (lf 88520954929289) (lf 1008926169741606923) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042021443) (lf 1103490771363348516) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101206689) (lf 999910180299456586) (lf 15101206689) (lf 15101206689)) (lf 3195139)) (node (node (lf 6509830175) (lf 125354795368502) (lf 6509830175) (lf 6509830175)) (node (lf 129206375243971) (lf 7305631303900850290696) (lf 129206375243971) (lf 129206375243971)) (lf 1621361843598311524) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 116561923440716) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301387) (lf 8560226073697495678984) (lf 121510062301387) (lf 121510062301387)) (lf 16712081641)) (node (node (lf 13758505101) (lf 3441003) (lf 13758505101) (lf 13758505101)) (node (lf 1433771) (lf 1035951066443415606) (lf 1433771) (lf 1433771)) (node (lf 1728595) (lf 8191075026037589147668) (lf 1728595) (lf 1728595)) (lf 9372022478413690945710)) (node (node (lf 46730922074131) (lf 15435874315) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578646) (lf 1103464381204840456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832738461) (lf 828759099197227040) (lf 14832738461) (lf 14832738461)) (lf 2039929)) (node (node (lf 14698127515) (lf 123155503644696) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289221) (lf 1103512762401538096) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 131955623329876) (lf 15369281699) (lf 15369281699)) (node (lf 1695823) (lf 8781316788803793485836) (lf 1695823) (lf 1695823)) (lf 1071986469458493610)) (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (node (lf 129754184630412) (lf 8486529206778466173004) (lf 129754184630412) (lf 129754184630412)) (node (lf 1531270608053633044) (lf 8191291198819703324692) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 141303419363537)) (node (node (lf 1237015) (lf 123154362794038) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 134702523580428) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862875) (lf 8781695102167609573408) (lf 140202833862875) (lf 140202833862875)) (lf 140753864851676)) (node (node (lf 990879889489084564) (lf 1035911484024733720) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15637995717) (lf 1103509465343000646) (lf 15637995717) (lf 15637995717)) (lf 108203214782563847118798918) (lf 3227927))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 828753600296828940) (lf 14966972619) (lf 14966972619)) (lf 62129856897103)) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1026940568519524438) (lf 12819243183) (lf 12819243183)) (node (lf 2040021) (lf 8560036930209727168534) (lf 2040021) (lf 2040021)) (lf 811091)) (node (node (lf 1253401) (lf 1008922873824018516) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 1103503964831989786) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 8560289140584953397286) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 1153061708849987774)) (node (node (lf 10805829783) (lf 1278006) (lf 10805829783) (lf 10805829783)) (node (lf 1044949476048404616) (lf 8191020976244990836744) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9076870068535266394310) (lf 3244321))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 15637880997) (lf 139653412798566) (lf 15637880997) (lf 15637880997)) (node (lf 14027448525) (lf 8781559983183671934988) (lf 14027448525) (lf 14027448525)) (lf 132507192058063)) (node (node (lf 1204243) (lf 442379) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 8855464095949909688410) (lf 1450129) (lf 1450129)) (node (lf 122610245066907) (lf 8191291199919214952470) (lf 122610245066907) (lf 122610245066907)) (lf 2007253)) (node (node (lf 12416393367) (lf 1144034160575987723) (lf 12416393367) (lf 12416393367)) (node (lf 11953868503918561476612) (lf 1103512761596231716) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 1044957171689521246) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 1035947771532460122) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314768067) (lf 828753600028393480) (lf 129207314768067) (lf 129207314768067)) (lf 136904835916005) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 125358016593996) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 6051198665889813790732) (lf 112713566560397) (lf 112713566560397)) (lf 61030076604459)) (node (node (lf 13758603405) (lf 3244399) (lf 13758603405) (lf 13758603405)) (node (lf 1925291) (lf 1144039658134208566) (lf 1925291) (lf 1925291)) (node (lf 5839151123) (lf 828753600833699860) (lf 5839151123) (lf 5839151123)) (lf 62129856716849)) (node (node (lf 1243039678052057092) (lf 16107233392) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12819259563) (lf 1103478674856214536) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701915) (lf 882806692772347936) (lf 69825498701915) (lf 69825498701915)) (lf 25233924200)) (node (node (lf 981871590655615122) (lf 131951596797976) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 56630687883331) (lf 134703731900490) (lf 56630687883331) (lf 56630687883331)) (lf 1603338648727339044) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 15033172054) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 7453160222693544607756) (lf 7449747535) (lf 7449747535)) (lf 15906726093)) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 9150621000632472748108) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 6125039690877872898070) (lf 14295802005) (lf 14295802005)) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 128649974431755) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 1103503964429336596) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612367) (lf 828755801064947750) (lf 140202699612367) (lf 140202699612367)) (lf 1720444884563640382)) (node (node (lf 1302559) (lf 9150566928849641881624) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 1103509466014089296) (lf 14027382921) (lf 14027382921)) (lf 135805726957799) (lf 3408153))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 128657893703776) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 7453250294686092181516) (lf 16040845519) (lf 16040845519)) (lf 61030076833871)) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1026943867054456918) (lf 16040452267) (lf 16040452267)) (node (lf 2039961) (lf 891813891356016662) (lf 2039961) (lf 2039961)) (lf 2007267)) (node (node (lf 18143619751945) (lf 123154362794070) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 134702523744288) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 8191291214212866113584) (lf 15101321425) (lf 15101321425)) (lf 17249067249)) (node (node (lf 12819095707) (lf 14631010394) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 7010438362724686807048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9076870068535266164902) (lf 3195173))) (node (node (node (lf 221195) (lf 3424613) (lf 221195) (lf 221195)) (node (lf 15637815433) (lf 136355548954736) (lf 15637815433) (lf 15637815433)) (node (lf 16174948559) (lf 7010438369321756573716) (lf 16174948559) (lf 16174948559)) (lf 140203773485287)) (node (node (lf 5570224147) (lf 14228185172) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 9150612004428334268512) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 828753601236353050) (lf 999920078253801626) (lf 999920078253801626)) (lf 8121147479)) (node (node (lf 10805780617) (lf 1144037459110920203) (lf 10805780617) (lf 10805780617)) (node (lf 13758931139) (lf 1103503965637296166) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 8781650087062056714310) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 123705863938201) (lf 1035953269090599012) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053962173263995074) (lf 936849886690279432) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16175145191) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p36716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x532776c64d05693bae326842a9b6b159c6da407381ae01ca1d8c067076120363db880c9dd3190415b4ee78cde3b963af87589067203c4194ee3890610aa770c7930f8f232c3e34edf81f205640a24edd80520e6a76dc1e11d993b660eb80c89daf0b7c34b4ed58d4211ca125c05d04951e962b7820481671e940594ed3907a11ba768c0f31d9f113c0644ecd81e63b2e22880c89d9311740644ec781d603223d8c8a10f613b1634f84709d8718643674ec185ee032275fc0811c953af641087869d771f244114eb98c0e1772442c8b511091e86059882f0f413a3e1ab8e8e8fcf1f9c0594e0b858e382a75bc0f31d653ad6411882f919a20ba759c2d301913ac603f82cd0f3f0164059879f11961e1c03780071c193abe17d80c89d5b18643624eab809a0282741c1730176082a718c0f31d5120960598e31028d1e8e059879f0f46232c45d8787104a3a0c1d14ea980ca0b540644ea3839601fc7514ea78a9e11ca752c4510a991fbe18787ee9d4703f4750c30f1c953a7e24280c8811700c40454e9d81ae11043b94e41887201647204e9b80b20e9274cc0d7088e16cc3b94e9781661e7c465883d08e13a5624580c89d270164004806c8f531ea40594e8580b23a122ffc5ff0bad0cee39d833a9d2301640ae81469d1f187c1f24e8d8aa236aa745c78b10811dce02c87729d131ddc1d34e878f3e02ca742c0b30f3e232c3c3806e9c1b38341254e83801201ba45ac8cf116a1b6a035c05900d53a063c587fe915b22b40394e7f81aa39f602c80729cf705f40db406b806a01aa73cc15d01aa0b043f74e7780b2389a71bc059006e01b270cc55108e51fbe02c8e3710d21fbc1248011000e386271bc0590f1e1eec71b47e78fce093a73ac7b70f95387e00b80b31c3e1dba3fcc8690ff139ce16c86929ce3018c0f2814e903b22ec40e4e6f843a0ada415c80f105539b63d080b29c4302cc71081869b5702cc2398dab0f3d39ae16c86c49cd30164066808700da399e3c587969ccb127428e84e89cc71474580429181020a42730c845101e1e723cdc7f910d21e6a701c49b1c051e063c0884e9cbf372c2aa4e5d8df61c6a72dc8d510b7233c42d48c1918623023d3c7a70165396642b887711b5212646788489caf1c1429287409cab0f143674dfd8bce367a468c8d311a237f2729c6010bb9394622980c88feb117c2a44293852602cc70f87f48fe7232c3f94e4f842a16d412847eb91761faa726c7d70f1722ec3c54e4b80b602cc71881489c6b1fd471a82ee8f2b23343ca4e099c120bba721c6190d8d38be6c8887a9c27167c36d8e1310f538ae46687f48fcf38bc3f5477b80ba390a3bbc82b01661dec3d4476d8fce1fbc3b687770f0e20a47154e498f4602ca3b9c0b30f3e1e8c3b687730f0e2094715ce2b00dd391e45d88249c8b1fbc43488289c8708541254e4186ae0e9271fc1ad040538f61ab84c5075138ee078856f041538e62b1820a9c6f01ac00281449c6b23343fe4e33889a0322716ce2d01651ede45d87b69c631edc717c8bb0f4538b63d28dc1028920063bb88009c5700241d247b391961eca714c05b006a03540ae8e2780d622b605988ad0f0d1f3645087cc9c2b38543f34e2583920512711c8cb0fcd1f2646687c89043232c4104e218f92387e46687a09c3b1f4c0fb4e1b820205323dcc7b911421fb270cc14500d6385e3d98e1591961e1a3d6c8cd0f59384e46988b29c231ddc3f74e0f91aa225646788949c1b1fbc05987770f4d382e10a82489c1302cc3fd88ad91961e7a3bfc77f1159381e6c987189b2f1bec6cb480b8ebe19d43aa47838f06202a702c225044e1bc2701c4b31c03213c38e87818f02231a3c2c78511a137fe04a84349bfb1bec3a047858f0a22f438e4dfb818e152a6fcc6f30ec6185c3944df79bce15526fac6fb0e390886110802c9be707cc2aa4df18aaa12644388def909612ca6f6c7070e81201646988049bd718543624de98aa6379e42488cf10dd379609f8316916f22dc36d484b9186212a6f1c70f0ea93786088810f0de11f0e3c087c29bbf211c42cc8d310b1377642c88d311791df63be8809062d376e423885391a6214a6ecc6ab0e6d375e01380290b293756386813f0995374e39e86a31ba3234446988a69b9f1c646e6c5531b97230446188709b931d743944dc78e0e0cdc18a4dc5893212c210fc21f043a0cb255fc45b1b652af6287820695770414095456b86c215aa55cc45506c2100255bcab7157217942f58abe95732b042f38abc956f2aec55c85e9156d000600380010582092c6e1c2ef0fce232c3fd4dc191421ee26dfc5bd0b8a1bc26dec0c10059088610f82210de136ee22b84009b731b1436782d91b6f117c0644db588a236ce0ed854490c7232c4314db182d20404096420d8a1e10d2103c20d016e081a6d7c64d0e6d36b623788211b57232c41e457385b21a522b5c45507f115962b9856b0e6d15762b2855d0e6d36a60ed82028a8f0d6c6d445438a8e03142a14da9882a369e22683f89b4b19343708da38a2e1cda6d0c3db0c49367e38d859f1b3b22fc43ec8cf10f9366e28787369b330f6c276448f8ba6361a23ec47d091e03226cbc71b1b2b1cfc6c9c8bd1b23234c4684d8f8dfe1c726c6c111033d362e380871c9b13128c252802c9b0f088c16d82589b0b14746c1c49d09cd) (ReplayFast.packedGroup 6 0x1cf2802c5790b3d400e24c84b29c07126470150019bee12ca709c5791c253ffe2928e571ffb15547fdc87511b5380e72b84b31096235a09ac6fb1c0504be09a801b025d3fe6329873e9fef0b741a04ff58c761cda7f9c0e709293fc62ce887f112d3fbe3b187369fdb190c3674feb90be20e42084fe98a3e15527f3c84910fa167436b84b09fcb12647f1c84909613f8625084c09fbf182c2d14fb5813e3ed27eec509013e3f6e0cb81ba9f933f247e84fd98ece1cda7ebc84b09613f5644c86269fa70a7c1964fd18ca618927e7c5850c653f3619883289f9714241f884fa9f93224c41a4fc790de154a7e2c51f09d53f0e24d8def9bde21727e0c50b032e13f27dfc1f30ab13ef609484c09f7716242c3802c9f73118c2a94fb7896612c408a836d1f6b06f421a81eb08c615627d9c4a109f53abe1798eae9f631b7439b44938cfa19ec0648fad092615d27d7c67d01913eb610081fb01913eae4608d8a9f530a7c31a4fa78b0a16927d2c29f064d3e8e41c885e9f43020c03e8f989f3f020c0408f929f3b189c38c8f9b9182225a7ccc469081d1d3e3a783289f2f39947cac85d11821c727c9c57b0c4d3e4624d84ec9f1f01744148e471c223924006824a9f1b038c0644f8b8a121402442c8850b713e261fe840106b608327c3c3571f0b0e947c1cebd00dd3db622d81d51eda13dc10085449f03076c0788eca9eff00dc7bec0d700dd3dee2c586329ef30344204803d01113dde01b83a51eeb3af40364f73808602827b8c4530d213bbe0848eee9edf19342194f6d89ee36327b5c0bb01721ec42c586929e4b1a6c2d786669e3b073c18781449c6b034c01e8f1c8fc318f47924233842638d208fc7af0fc21dc4119811e9ed3075c1054565835a01241578207026a1bdc2b24f6783b2082a778c5931de13d960148105020e0ec47b1c5c90b9e1bc27b0c5150e6d0d8e1b283630de1388604082c91c413d7e71582949ebb143c2154f5b9c2a092a7acc00500e13d5e44e885d09cd3d5633d87529ea7126c2734f518a3a07da722ce4504993d3e22d83b09e9b10f443b4f4b80c6078c0644f498062102c7a3c06d1e8b399c0444f438c7e18e27a0c6850ea53cfe2c285a29c7f18ec337863682d305a471f4ed980c63b6235fc6c30d7e1cda79ec0cd006201b279dc2cb1c913ce6271818a9e6f144c39b4f358396061a799c78b00e13cc616b81e71d993cbe0f38db69e5b0d3c1d14f2b8ce2032277ac1e300c63bd2794c24b002a0e9278fc45f1e3d3c9e16085b10d3a199a6dbc2e51b6d3c962c2863884670dbc1194e459c8a0e9a791c58b0bb93c8631d86389c9b39340fb4f1f8ea21ec278ec40b01111b063c3806e8d7b1b0435e87369e370ac439b442781ce06cc21380a09e3300241d14f17858216c434e8dc304953c5626281489c3b21dc70e47b185ca1a523bac7b10ee93c4e1ac83b09e2316b41d84f0f8ea21532786c03500dd3c2e708878f1cf93c26379831c9cf316cc73c877a9e0f16cc782c34f07493c0e32082b49e0304040a74eff8af2367a77ec48d0d9d3bee1728ec89df3120c3674e35857e38d414a4edf8ea20b941a04ed18992215c36d4ec590b2139a751c78b1cf93a7670b806c86bf0d7c1ae86f09d37073443b474785ca1d1c1a04d9b8ec2366a74cc8750aa53a460ae8e249d1f38443c7806e9d0f093c73cce45074939a63c5806e80e701640394e0d80ba38323f3c05d0fcd393e06f8ec49c7b020c74e4e2985823a623b6c05f0ed938660e18e28957b036423748d3887a3862467c0831d1d23361668ea29197017c72748c3888638f245dc07d1cd122e628b8abc916f070c76f48b380ce3b42457c1c31d2122960e18e78914710ec74d408b80fa022a037c05900dd01c602c807080db0164036418780fe061a124c05d0491062e03f818a874b017c1d2408780fa021a1f0c08307c10e8e02f83a28753017c1d443a780be0e9a0c4c07f0311093602e824c84a30174128424f80ba093a0a4c05b0291051e02d8146828b016c0a243df81060f7a1f1c08307c5022603e8088811b01f404648a188d2103214ac08105290f9604183e4913b230c45b485591862152404c8c310111f0646187c090ff230c43f4837919e20da3b8c8bb0ee1223645d888c8fc322ec3f047af91761eba43bc8cb1d0d1dae465876a905b232c44e4817919620b240ac81710291f1640b87c490eb21dc43a486190ee218242bc87710ad213e43b884e907721dc41d4899915e2262443c8af110d20e64578838910322bc440477991a61de2449c8d31125203e40788a49123203c448486b901e21aa422c80f1089207e407881e90d321a4451488f90d2223a3f1c8690fc5219e45088668fb322843ec476f919a1dba40dc8cd10351f7e46687de8db722e436d477991661b6a00bc779002d1dd63ba80168ee31dc400b476f8ede005a3b5c76b002d382e02e8e0a9c4b03f402d8e249de707047794dc98de6372255fc563157d2aee0278aba8b4b1bd42d2448f80ca123a12cc06504b1054e031815282ab018c0aa415180c605420a7c063029d168e37a85a28b571bd42d545a78dea169a2d4c6f50b51130637b84c08e531bcc3944d8780ca361a77bc7610e6d3bd61728e50829b018c0eb81710299386e0eb806302d2386a779c07f01f6061a778c59100593bbe03181d702de)) (q (ReplayFast.packedGroup 6 0x186c26b831111ca1b6c09f830902b605742ab846300ce01841eb836d126e24bc24c8df709691b6e18488e50622056c0ae855708c6019c030895f09ae0f5c4a8836d0aaa379c25c4311861202f405a88e502ae082c2ab846300ce018436d831102be135c1eb895706da43b43868499211e12d2188c0d9018202f4033806500c6332c6668cc7197e152c21d85b30eda215c188824a90af00540038f848db7155c18480d9017a02d4472815704160304033806500c623a46658ccd198e32fc2a5843b0b661db41278311859e0b34667875119890c2605e80b511ca055c105855708c6019c031806106222f945ec8d5921da135c1eb895706da1264474806300c22f9c0338be100ca2f6c2d980bd01822f942a5870d12b6132c2ee85df10ae15dc3a886db06122f7a188c0bd016a23940ab820b0aae118c033806500c223d409f895f21da135c1eb8bf317ea2fa45f7836d1ab216cc187831112b635f45f648e5a1e2372405e80bf0682030426f854b11d6239419b8d609b931c3c6e450f186362382873c03700da0de4803c81b0f113dde2bc859c9bb71e1c41083a292b724f44ad8965093204fc6ed4e998c961cda740c06b0f0e091c43b4d81869e3dda6bfce8105dd35f676f85de9ab3030405e8d5897e702f405a806102ae07cc1058bf29ab31c3c2a54d5782b22f72647cc8f02ba057c63e4c8f991e056c6614c8984a21ee40a44be397c605645ea4bd782ba34922abce9902ae155c06080bd016a135c2a58bd7041635625ebc0bd0182152c0ab8021003204c4031806119122f940ac8bd69913018c6ab815f19113566031806117e6332c6abc157017a02d4010801902b605741058131192d35566be8d571aaa16bc6ac4d7d9b0235f42d88d7e9b0316cc2da8d809d33137c4704c8ba00e21b2642c74119073a6446d455789be155c4704c7b8a16065c0db45578aae07cc48648e983e624da2abcc7b017a137c05a870f21ce1c9c105806117e623a426b855691d301840338bef17ea01945f485b300c62f6447288e9061e177c3a88bec98f7137c47084d718f6155e47f8903121a23d424c85571903437c6ea4c7b8042137c00c90e709ae04c405a870f0e4e0304033806301aa31ec48a90eb11c205740af90ef19060f1424a8c81080600dc7c3806f190a1e2420d87950112306263dc8e100ce0194031815d02be31ec64185b3191543be0ae815f190d43b60f9895ea1d7019c03286750bbd43a6285873692af239c0f989569bb7132c6ed84b0a1cf1c3c30d8dc8a1cb0ccc18a50e38c9616aa870c5830bb9437e429886c9d271e344138e930745437631786310bad436e1608e0ca1b31db412550d783ba43560ba814ea1a70844868c2cf0495433e2378e699cd221027aac75f1ea93a0e0628e82a19b1a042c585d6a19702ec05c87510d2d1f3e1ad83f88f371f3c0c3800500221e6a3e7c7cf0f9a1fe43cc8291000e021a864c4e503150cee0e982d106751e6e15f879aa18f072407e8148a18b016c0e887a6a1870da437850c189f215aa85fc2c704a11b3602884bf07351b26364872d0d9942f60868154a177073c0a450b988b218b41b483fa951f1bfc3808a8ea16f3eb485450b59132217a859c8bf10fa1672858c675215f1c4c3a950ad8dfa1c62855c57b0b3942a62888574a14b076481646d38a3e429436b86d3214f1884707873ca14b147c806909c895f1b5c25785a0a1470fc42194c418b063102850c83b110515b6396856d0419427e3298ff18af63fc4310509d8a3e139a84dc6510afe188284cc64d013e0ada84bc383072600b276ec01b1db9425617486a4a12734fc6a4861f1aa1424643f88aa9eb73d6c037508f908e33ce42984ca988317e42d1480b8e26202a61eccf31882101461e4cf3880e1024679508d8e221ca2845c84f096142261ed8d84a10f145c2185085888a19a443487a6a10715ec2cf508187b6188283fc3db09cd41f624d84b29bcb1c346f2507b87b6189a83cc4a10a0116ee2dd86f0a0ef191c15b5075910216727c3c4411f0d1e0e38087828efb1df446b4783862e1c743c188c8a0e7213c4638d8aa0e3147c2744f4780623d1a837c89d11ad41b633786caa0d73614834c51d20cf216c4378554a0cb020415f87a6a0c7152c05b84949d6b11041ab83a91d6a0f92830c5630a95417e0798494a0bb0174108876aa0b711141ab85b50751416607e8824a0af020c2218876a0ab0b340e98e48845f084411750538e061cfa828c0ef2045413e077904d83b60322468c8d11179412e24d84e8a093367438d50478af61682822c407080a30aa821c6a520831dfc4624f759eea0e8a81fce5b09d11b5607880e318610c6621d8f83074d0c4e18986d5063140f630f8232a07700c42038088a07313941ef5037809e04c23cdc0870f360a4281ac5d304b140ce3e68799011140c60e480fd030d40be7458470a05b0b74064502b8c7e18d2814c78d00d9409e07c80fd183510a62148647092940963b78788a04707640645021806601b2412c05b104939d60e481871cea051a770cee1010d407e029802ca03b1d843a9501b817602e43a88692a033025c15b50178c9616a280ac2bf04260a52809c4490b5e0e92808c1dd02120552807c331051e0c9a806c86111b6217c44c86530c421b4439e500b8a2e027c0de5009a006149442390079b22) (q (ReplayFast.packedGroup 6 0x362c6ee909c8f070a3c194907303d20bfc09b89e722f61e0a7d5cfab13ad36963b391950e6e42946d2519d93be41ac4ee519b94a6297c8358a449d2f037c74b478394de29b450583370f053f5617c8d931faa465a8ccc7630c2e3fbc20b86cea29f10d4397914ea32f10041ad8483232d3fbe3798feea32f10d43978ec29fab364c200818506b60da41ec82a9202e3f528cac7670ae9452e7c88ddd0e3541ce3af914a9fab0a3c4f389db13be278c7c8857b1faa217a6d2c6e30651364e6c9809f0a120fa41f68297032e0a6c7ee81b909fa045408386ef1b4a0ca40ec919506821d7447f8925120623d48399002a32b00b48289193809e0aea8c8c0c30415463e2ac91419b961c7a468c8d10e39364e8a08d928c5315fc32e8628a31b185477c518b9b2245ca8c4c5fb0b4945fe2429145871a10d26c9c50909fa1b8439b86ef06520cc414d84a90dd60fb414783d91b2645fc8a2876513ce27b44f48fd10ca6226446c873f230f1bec3828a48a28b0fb48bf833107b2279c4f689e1228a277444c88d91cad46167e88653230722648c0c8d90e7d45fe1ec875d13ce23bc016917922fb278c8bdc9eb13ae44f62bd913d1b15364e28484fd0dc21cdc377832906621d9c3af876313da27844f589dd13ae395c6c98d8aa2f30e6412085a8a2ef184c1eb5175913a225a8b9c65520a545c60ea80c8a2df18342d2514b9f621d5a8a0d141229545b611e85a8a2d71bec32e857f224618a28b4c8bf1cb9459e7cd90aca2cb183c8afc23d0b55452e14d819d22be0fa41f688ef2292452c0165163847a16928b0c8bf0e311b5e36b8626a2bf0a6c0ce8509086a0fb41c688ef0059457630385daa2b718342d5515983e6261a8abc6130b55454e1e89152a2ab1d643ab871321b1454e1dd85daa2a31c3c3ab514f8d961b3c16f85f50d2d453630c8ef8a29703cc11d82ba9faf3f5c44b514187da02748a05149852e066c064514785be1a4a8a0c19d228145164f48fd113d9450e37d870114294506477829b005944fe0ea8208a27b3e6c31350cf81b2433a3cdc2c30f3538860e58e20a167179c8594e9381b23a4a82ac05d20a940263829008a0c71144831431981b20c62792c4491e493d9622e8f64a27710fc72751118dfe444287ec64121f944e60778f68807700ec0444d5980ba3562369c6530da543260e690c8a1471424851442981ce10a2117c035045d414616b9050a0c3076c8304e7581fa39d277ec7671df93be63228ef89e93034c7a448d381ba234a467c441119d232e16588ca9187017c461512f8a1644ba487c507121d441e21c9106a2070784881508f83c2423a667c039199d24de28b8936a1af042486b51378bca401281ac2e3206944d619b8dec9dbf079c76f48b780b622da045c0cd01153f3e31e8fcea1631d7c85844278092109a6f1c75d1bc544ce13d82810d9144c62da8856a25f065c27f512d832e44ae27e86ef065944a630c83d6a24f117c892c2df019125ce234855292cf020c4b38d8512e5248637483268f031e046c7490f832e442a3e0c5f70e5217642eb83b504ba169a275d12b09d6192c489808300fa103c41a88930f8113ae32589130c8e2484041807d0c9a23f4234890f09d620e489344eb918a13ac32389210d42136c493890512031bfc38c47c19f3e190448e44eb89d6191c49044eb8c8224742758f9f120113ae89289170f82190448e872d00fe020c44d889510c222a4352864f0ca624ac857851b09d6242429b890f225244ae32688fca24b1f04320891d01061944892909a8f83190448e87c11203192c48947c18bc61cb47cf85e50bd6225c44d8917124e1f04425885510ea1c4426b872912020c6c48284db11c623dc24c890f027e1c340f984cd0ab20594258839d08c601a41b683d6a25311a47d086a9107622c2893c41106e213444805125912a22a435251239f361c72890c6ed0bb9447e0ae85dea23b1aa4820871ea237035c42b50d988b20b7c317869090af215c86c511988be079c3a88548a17f085485f51178ec21d5a88ac04f0265444e1b89046a2231264266510f85460cb245dc031117536de03080e11b6d443610882cd04913dce0708f72a217128427e51098b1e00b2703c6fb1c0e1cf2883c351080a0f7a0b4c1d701c605a2882c0410b360de2881c45709f21522880c51121ff1d9c5f6468f84360962346c68d018e1a3a87ec29f056936ae16180df0d4236aa08fc03f023d42ce37e857921661c6a868c5b521a143ee3b28736a1f3145c0de50f78346028287ac49b09611e163c2873ca1e71fa412450f18abe43b62718544a1d719b42ed508f89f2067a832c1c301b6209282cc2910ff24192409c87510253e160e88df7898a051a6bec5090861356604082150edd333e067808899971ebc3e54cc7861e2292662ce4d00d932fe3c3806c9827195419b905297eb08547064bf38b62434a3bdc2c70ef52fbe4688e5c97db191c39b4bcf982610245e742178432085c3bc4be98e321de445e4be58b0616923f7c82f0fd1177e16687ee8bb7177c37285da91cb02f405a88e497bf003c1d44bdb8d7a1afc145495f89f6067a4adc75f0e6d255e37d873c92a30fc431949378c9a027c21a48eb8422436a474c71321d523960c0820a8edb0d5c1ef46db839241622abc5070e6d12d643a85548623191431d83fa8613) (ReplayFast.packedGroup 6 0x3ed604f91ed0e3d364e8568a768c5318a46c981349f570e2c49b4f9d804a47ca36bc6f321f51b4624d91f687330be415d413585360a5c14783d91f3a0e1c3688399026a427436b8a3714763f44329889911b23edc50146d787b2452c313857f0dae3f448e346d7a3ba29ca09ac09f0a2e0f64529891b146a29f47da8a7b071624dc09a844d0912478a1ccc387239a145c37a873715720f648da8765237246f41cc914b0c4a189c8d7857f14ed0e6628b86f50e6e1d9404f890707324592368c29b1f3a1bd414b809f051e3f548f48d9b0da223fc1cc8937089a10041b4916c8da30f6404f91ef0dea366c36b8ab90936452c31385770da215fc8e98a7523c2297236bca2d14ae29345038d8b117e47b444a86d69f3b0a5c14783d91f863e747d59155232e46b444a914b115228c451b8a3b147217ac83951ad8c4e15ec5378fd114d5465e5278a5714aa29642f58fd120e6224c45351558a2e0f6437987370eca46e484e914b0c4e15ec52d91cb14d5452e24d809f0a2e0f6444b889b109621847c881850376045425b836d126e113420080250052007c8d6509d94aa29643298fd1113223647db8a06a0e7194c84f86a306da118c49b4fb78e0e0cdc39f4fab813e145c1ec8a6914a628d453c8a7d1f5629ec37d85eb026a06148a541358376045409a4fab94a628d424d8a7d07b21bcc39b876514be147c84e886111b644d45074f9d9f860a3c1ec8fd520e645548e28fab1f6e28c451b8a391f3a280a7dbc09f232e126c7db8a0b23e2296a8f0d1ed0e393ede28b857b0c4e225c44d88c1109621d47db8a61141217ac380871aa32f126c04f8517232e29b28e2ca4f14ae29545038f9d8af617ac3808f9ca2ab0a5c04f851708b243642008713004a00a400f836706d20d6c49b91ad064a0c8c378872b22a946b60dd81b9026203c48bec1f9019141ce7e18fd5013e29a45298a3514f229ec24d85eb20e6283c380871b23da45f2839ca53093629e404f851707b2193c22c840106b624dc23186a323ea22a27e1c297013e145c14783d920e63f0c8e291ad146228b451d857b0c4e225c44c887f11b2478451784870ece24dc362836d0bc642aa8f0c51f226a280a8d6d1ad090e1d9c49b83cb0d8946b628b809f07b2478424d91eb235a296c8cbc57b0c4e225c44d884b10c2465a8f5c51714de29942bd8627112e226c42591eaa3c3145c7f783d9149e295c2bd8627112e23046c58a06a38b027c28b8459080200941ad893709161adc0648737031e1b8c0dc81d906513f0e5298a3523c23f0a839d0731f6236941918401238a06ec0dc8029003e07f409851f78e3a22fc8fac84910b6465e2598f91022a06140dd43878a2e1bd439b809f0ece465c1c3839923e7030420051978dea027c28b8937232e11342d1836908013ed65298fb5146947c66c591ed8a2e47b21ccc517070e0e64200802d017603140c981bb0372048410551ef8a2e1bd439b875f1b36027c55c8a53146a29ec52f8a7909360e2c49b844d08020da48e98a71230247b645f88c7109247ae43a8fb6a3d3145c37a87370ebe477486c51e781e206e28d6c49b0a2e46b442e885b109621bc7db51e58ec242ba8d3c36d126d3f0e1ec8fb5090e1d9c7564fb594fa145c52f91a7235a3f0c1b6885b022a21bc7da51e3831e03228f0c4590d2610041ad91b1890624da8beca5f1f571d846cd86dd0ea52fa62bf86fd17d11e0e42788828bc31c4c2f046299b260a3c1ec8783236245f47d5862913b546e651691b91469477e37d8f959f2a46b2314c9e713da277c31491dd13c9471e8ee8a76a30317a485646298e06197431491c711320cc48c051c7893615fc3818629112e226c44e886105fe471c7c851dd871631028e8c58323a1476e32a85e91b2d476619b8a0ea3af0db462051d59b0a377c8014fab93ce27ac4f48ab9051e0f647d589d71b1622fc44a909b0c4e47544f24fab851e0f643278fab0c4947562bb91d38e2647462fd85d6a2fb46c48be51cf8bd61a928e6c4590d2546e68dc8a3aa397293c3698a6ea2fb0a3c8be51c9917e1c7a8bec3d922fa279a7d5cfab112d47162008025205946c63c18d93236247128e3c185065146d62fb8583236946c63b28fd507b246c28e2cd931faa1bcc3c183d90e6e143c8d84fc39f8646b28e1c2ff0651470644a91bf91521a8a8deca5f14f229f451a8a5314e2147c8d68e5b23771c0c32a873ca37328dc3698a2ea363279c4f091b113d946de14582a3051146d638885d6a36709ec15d51b193be1b4c4f44ac78a3e149456351af8ca619745394fd58de61c3c3ae875308b210041b383691fa91e0e8d48782a35b126c84e51ab8e1e3d528d4c45908f60be48ce51a38936468c7c851a794a6297c53e91a5893642748d1cddf09613ec67aa875f1f612b862968ae0a3433f9c45f519d8c321b223c1c2f90f05453e4308d849fab1c3c8ce47839faa364c200835b06d20d9c3c186f50b4616a415491970e5e105c365914f233a1ba43a68328a32f1af421a47839b261e0c1549196a33b1bc418f8756a333120c21a517b8dd20ca26d2c33f20e51e0e6c984011faa00941ec82bb0836025c2108da50f0607ac8ce89e08f070f646c98401004a3f548cc82bb0836108414b8097019236943c1833f22f5467e6c89134a2f727844ef89eb13da275c4ed8ddd8936)))) (q (q (ReplayFast.packedGroup 6 0x28ac24e91331b4a285a899d205117e216c6cc818506593586899813514763f5c8459209145a2ae41fe83ff018e031422c835b1ac214b4515519ba402459e2f39166a11704d451c8fd7145a0f64517908b0ebe42c4519919b1bbb3774518519ba40a22fc42d8d851455422e09a8a2f211644ce3239230a1173f5c09a8a2d1476147c55c83fd07fe031c062844d08b20d6c6b0ca3b14060d0419b8d61226644a21c3d2011c1e0e1a441d08b11053e5624c8adc9bbb190c8f84135826a36946ee4dff8a2e37fa6d2c6451fae3e749198f951b4a3ec47574ddd8c8e3f5c09a875f23f91b4632391ec8adb15b438c41358c8e3f5c09a87630de61cdc91991fc826b3f5c09a919b14fa294c53d8fd707b21bec916850f1bba027c36851df8e7a483c2a9519b9fae04d41ec8a7d14a629ec8ef8a5e826b04d47eb919b246a105c7f752358ec62ae430b86c50d9e39ac22c869708021c441b4872904c617728cdd19b07f948ce28b8ddca41311349044135826a1d9c7eb922d090e3ab422c8f89013e3772916c76723fb0ff48f6c2f923dd18a6147832c870f1974381873c826b04d47eb8f9d070e0ffc01591ec870f37747eb83870c52027c11c82b8a35b0dc47f34f959bba18a484c4135826a3f5c91883d907fa113422c8f9514da289c9168a569f2b3e5452d8a1d245a29327cac6fb246615ec7ca8a1b06e246b48fe52338df63e5452752319bba18a4917522d893648b209acfd707b227b45378a59093648b45148135245f0be484c522d86e212c442688811072226488984111f2608b4042828f0571482624383fca3e347c49048400a4571b7436f85d6a453067c9144d358a3e34d2914c3410655489e2628c329faf191c7eb5225911e20a2911c5250e7948862f1921ca43f066c19f84fd0dce1d5a6fec5790dfa37f290ec2fd0d9d486e32786211c1e3eda735ce6b0d9d486630686cea42f121c2ba521590a21f140b05213890637aa908c70f0ea5428620890a10b41483e231864f0d8948366e28a44a25b142c89650c386ce430a905c7630c121b12904c44d08b2183436252018afe197431051f7891a1b128dcc6e10e6d46ae0cb87370dc213f28cdc763089a11646f55195809602827ebd19523363f5c90091f70ec63fbc279832b237247ec8d583fb004a3abc06482b701ce185c36751fba4020d028dcc0b7018a0fec00f80a1237147de8fd919523ed481e17c82b4a40b179c856520386820c9a8fdcfd722ea47ea900c0b9018e0bcc1fd82b723ff007c050517585f245d28fdd1952336279c8ca919b13d63f5c8ca919b23f547f62ce8d9d1cb947ee1ec89e313b20dc44eb8d8b117e21f441b9113082208b404282b8a2d33f9c8b451e386d216527ebd1951fae478c17c875f053647bc1fd802523db00a48fd51e3a32a0a6c7eb91e323d947de8cd89daa3c71d8c30491f723c60a8c2d2836921720fec22686c4a3db46548f6919b13cd47ee30590970b4616ac1b48241005947e61468f73057547de8fa91f300520a8c8f783faa3eb160c2fa85a50b4609041ad8dbd07f547b61ec9195051e3f5c8cd91ed13da27ac151916b13ca47ce2c185f50b4947b67eb9195233647b48f783fb23e30da41ad8fdea3df113422c86caa3db0a6c14783d90e5e47ac47789ed13d645ac4f285830bea425c2d151eb8952067427e51e9889a0fea8f1c6cf0d8e113476b51e185f21b3a7ebc28f232a466c1ec8fd713b5474e1b88dc49faf279c4ec89e31fae27728e6d1d914f93f5e1b88f9309323f5a8e5c36108aa0fea8d4c6ef0651466e285819709fa44ac37084a906ce0a6c39b83fb0ece02ec0628dbd013206ec0dc8125041546562848629225a37728bac23d056940661ad916c9bbb18a46ee842123713f5649087569bbb18a48ba8f9d1bba121c3b391950e6e466c37183271faa40626eecddd13b5466e0ea81d906552b5e24d849915ad37768ba919b1b4a3fbc1ec89e113da27ac4ef8ddd13ad466e31491a906560cb4371873723361d1c3af834105e646728d4d175033e00a48d48400a38f0cb48e2c32703be067a8dcc2f9056d466e20d86bf056d4066757901905ca1b2a8bac62907da0fa4284912b033606748a4c8ef2291455e04e82b6a2933abc15a82b7013a08d401650199d5e40640644fd588b23ab23adc0b7229115b645f885b1b090e567ea91b91f3a144c14d8395013e453c49b844d08020da48b68fd5072a144c7ce91b90536027c8a78937089a118c37b87370ada0a5c14783d90906135c24280c9031e06e40f590a50ed20ca417f86e90eb6193c8cd91570c4a225c44d88c110ea362c2ac8a08a2af29b45248a57142618942bd849d0e1a45d28a7c35b097e00b40c981ba872b3f548a7829b1f3a46e46c48513072a41cc0148401089a10d41549156a29f13448a751bd8a5a139a8a7c9e71faa0a3c1ec89e113c63e4c4ef889b229e27728dcc513003e0e5c04e91b58802113421a51ad8bc6465e17c86c8a327144c00f8397013a100423d8434a2ab03141a0514b8aaa372c38c5149833e02ec0148400a1f7149456b4fbd8a260e5c7de487f912e21fc8554fd58942144c7ea84fca13b1d748a84fd587d20fb42508197033a3f5400c90738a260e2426084d902553f560ce829b0942144c8a4802d012e0e5c21a84c101e6464a7e3c85b1f8d3f0e014801f0261) (ReplayFast.packedGroup 6 0x63c1944acb867a19f43aa4489893612745654479891211e40645287866e4a1a571cd9115c54ad63508e08a21316348844ee38c8a0e2477152b3832e0ca2958c38509814abe382813f226a396672c84ca91a31bec46852ad830a3e5a679ccf311794aae0f9813f19854aa61d785dca54f0d0417282e10bb5396e32284349bdb147c8388e5b1bd94a96730846ea5470dc4889878321e94a863af867521621b1c79886c4a53f205c3c9529d8d12118243fc87f2519416615f9058a537037c34f82c51c1149e63af927885fb0bf424886c89b3b1c646ce9082a4f319146d15047a4f2411a6eec49d1bba13a2762cec510f54a6605988670a5d4a1e382849d0a5a40fc3a051518eba45449438544a52f026c87c5295837605e40dc4ffd9ffa1d02949c51722794a4672b83450aa9470e0c291c299171c143298c8b0aa94a3e3828707140926c628f85251361460e8c1928d8af6188a945c65114ed4a261f691dca50f1d746f1845f22a14a1600e8027026137766ee84caa507115c2a24e9f88ee3a7a85ad0b50c413b260338ec8895700ac25550798a2a065c83c528187b6103293fc31b1b9149f60cb91f4a4f714742aa4fb1893a14747d88e64a4f3216443d52778d9e09c41eb527586c60ec2939c1b724e306e4937c049026149b605d854aa42b04fc80181f3242949ae28d84caa4d311a47df4d959b2a1c727cbc6ff1f2d1f062c187c0a4cf193c28d8394a4cb117c2a25263821a0542930cc810aa5497e3898754a4bb03c4105925b818a12528efc86f11aa477a92cc45707f9495e22683fca2f7194c8bd52559bd243d2929c3cd0511477e382852523bd494629291ba916321d4458524f893a14746ea524d86da43d2925c31b0e51492623486a6a48f194c7db524584ba1772921c32d1fee0ca273dc1811cf549061698326a47f115c1fd516ba2d641048c0523d8a36154a3bac30306021dd408d523b8cf611fc36252398b06169a91bc6430b5548d641c884c9c031c0470090f49b9b373438e523389363662918c4690ca61a8a023c047050d41c624d9070847f08fc2d5522f8b6a436a916c4570a9548a68ee8326a4371bec38086fd15453f1e732851d1f8d48461fe920f88ae11641ca520b8afe194431152098e021bfc50251fd8bba175c12b8692a3f747ec52c851d149547ee292851f147947d68da832923e707640db4d939cba364a8f8d1dd065147b605d8544a3bb0c14183802ca36b06dc0dd80e30415466e8da8432a3330d6c1fd519787b61b4a8c9c51d1f8e36128bdd0431cb945ae32a85e90d45459e32491dca2931bd43248da2a1ff061427650fb893a46f2839c83b081d3ec642e88551ba937ae1ad83fe9bbb215442e43958eba484209ac1350dee43fc87d83951bba0ff422684590c8e3ec453d87631bd53ec61ca8ddd21f60ff43238a5f14a60ffc1ad8367026a452453e90731f61452637d851f13ce1454260812722922672839c51513cd3776839809f0c8a04d487d8ddca29f24dc4f3513d8c8a3fba899c64f0d8d43ee09a890f20e70e544f3506b85ea0a0a7cec51f21f50e5609a84d707291b4619b8e56872b04d437b90ff072a1b4409a83d914ae298c5098a490a3a12746c2885d10aa375426c89a09f2709942ed4ddda326144c7ce8483227a24da571c51f2269256e296851f15c50e563688135072a0ff44ad875f21623d54374917b07fe00a41fe86f71bba3e4c28a8bec9f2703141ec819f065a0a3c7c9916713c937761ad83670dee0f646ee851509821cdc09386431332296c5278a4103e641aa6eec35b06d200a4062819f0c8e0cb48f782a30b52278a4adc1350dee43fc368839507fe0d6c1b383fd08b2113409a83d912b6377428a84c1024e41cc8cd91330df62974528899b0a3e45260f99048a0e7296453289a303e641ac5254ddd87fe0da401483fd08b203140638ab907b2067c4f6919b229227924adc6d1072a0ffc1ad836906ce04d44ad85150982049c6ee8fdf149e296c4cc851f03e615546e5cdcb1be93f7e3238fde9bbb191c7ef8a6e92b71b441ca83fd07fe00a406280c7245227b432383ff005200ac4ad91f513c5256e14783d922d627921cac1350dee1914289895b0da20e54013802b0802031c062829b245e48a21cac1350da2144c3228f9d23260e5404f914f23310e5609a86d11f3a19148c98d89072a3774200802920e545ee28686471f6143fe28690fea2930d048bd85fea27b453c14d922ea26718048cb4adf8a5a2b7a891c6ed064d412672f871c8da304d448786d113d508de2c482370b491b4682486d0a117190c2c185f50b451b4636881350a0e243c8f586430dee0f6439b908b0ebe27944f686fd22464802845c64323e608e48fa46d18da2412632381350a0e128427e819b23d6243c1ca83e907da191c8a44d6188b21b22368c135121e27ac09a890f0dee191c28387370ebe27b425084fd0dee191c8e585070e6e1d7c0cd83d913c615ec8cd89d713ca1b448fd83270dd21bb490d85fe8da30f64147913c826b04d451a86d10c8a358437987631b4604d44ed4e0f8cba480470790529faf190c90546d19fae0ff46b087630da1377606380c507ce00b41a08307064d369682490aa9ac304d47eb8a3921161d9c6b08ddd026a1d9c8588a330afe3f5c51683d9240a22fc44a8f930c420a3c32787530dd2)) (q (ReplayFast.packedGroup 6 0x4ede27184570f9d4ed6271819ea76716cc42b53b1859a21da9d7c35708820e928ccc44d23314eb60f28152a757020403f8c42a753056461353a7903e1e729d2c64125d14e8e4cb89930a4a268a9d0c0e91ed14e7e2c185f70b494e768da939b83ae06da9ccc04502614e5e074820aa72b11541b083b0a72716c486987f1112217b29c8cf8f074a003e00789fd802a38324c5c9fd03e6262a99fc63d267d46262c19188a71f1cb415a538d8c8e0ad29c5c3f11f154e26282853709f94e1e0808150a70b078c0a94eff8dfa3bfa9c1c0352703035c9bfcd7f00dd4df6171868e8f031e046e2537b887211c29bcc1f31ffd4dde19b8d94a6eb1bac27e850106d248fa837d06f0e814dce2858feea6e3115c1fc50918d4642442ce5339880a1a8a8f7c513086919c68f786710c6545ce1fb84fa910345cc71791368b3f15ec44088992672167a8e0d1c10c414dbe02993029fe7106c7f95235914248d46e25335a66a37d29b6c4e519fd446e160911aa6d707540788e32a6d306c439b5367834e067a9b2c0df05de11c44228802a6c700cc07d80d526c3062c98c806ca6bf03b403081e71d954d5e16d80c8a6a311041ab83a2a69f04248474f15889a106c050801f009643f41fd4d1b83a23c5268cc62f228d330668d8d19098a33027d3c63d0c263e9a8aec67f22b9458e32086130b0a458a99fc5850c694aae33786c6a21719bc31a4bf98a0e442a483c903121a2fe4184851d120e4d4405e80b5041631ec4774bf997f22382679c8750a3615525fcc90d017a02d4105831d255524a647a890d018202f42a5934f120624a45fc8d8f117a36449ab933e97f3363c45e8d911cae14943c282d111ba231c43a8853117e212437f806500c2015c0ab84d911fe12648018dc52092154c26584c9093e070c06e843b1c921f043c58cf317f14d76327915ca6b7192c620535981aa22dc0198e9ca6af4d3c9aac71706394576033806522b94cfe0328525267e395a9a9c58b1f514d46010801909ae137c098534f9206243449289290a4a0c223bec7050efa395a9a6c4df12494d2e0cb91a8a67f4cfc6a6474f8dd21b9c0cb874f1f81127e07c849f09954d2612385b897af338c5eb8c00a4fb142c93e52ab80c64aac47a53478c5e0fea9a2c71709c14d0e14f869081ff03fc07c84b2a68312642644cf391a20c3c6798d8ea67f018c1878ce297f338dc5fc533d845a44da82ec5eb239e4106820871a8d8300d482e86c0a677036406e8164a04b40940375339a51a08b414782b4a66f028415d53359fca22fa999cfa9053e448a7d4c6411f513a4e21d8e929eeb05647ba53118c764c4298fc601263d2b2e3af8acaa5bf027c96f50478a16411a771c5131dc545e63269178a2cb192c8b2518d8ec646326dbc1e71b6d00ee068803aa14718fc851512b8a1644aa842c64b046d3a0602e8e8089271d7c2494e2d810642123e0c05b1c5910be38887c0885b10bc39a842c9eeb070c97f48af82ba3a4c6e088af002600147ba53238ec2141499153318d464104480532f8e261a2c3aa532da16219d440585f51e621b1a995d2a11015168e2d18237212d4ca60788e50a64f1f248184faf8cf63eba992c2d9209d4c8e29b8574a64302e405d8692a63f0bd433c86c8a63b1b9c37481128f3703443cd531b83aa082a98cc7c90f114c5e2e886f0a5e7477428a8d8925e600b298ac0b923212bd60de81b9020640da563c0510261256e4ad8ac715e94c4e0ec81b49aaf00b40c991f0991f07649214bd1991e2fac6ab8bd0a62319b431a516f8c8645ba987d2ed0d914c360f383289ac311ec6b0530b88a2152a895c19522554c2616982d90c694c1e0ee93058212053a981c35b00594c061ff858706b616a297fc0f9028d4bf61b383f88bf716142fd52c78dde1bb496352fb826a0daa95cc0b725714be69168500a5ef0b9434b46db898a1b6a96ec3ed08553e5628584a9032a3e5491f85009f2b142c96e84fd07f606546de4acf89123e5456752f5832213f2979c1230326044c0db817323e94bc60b88112a5df043437852ed817202ec34b45fb8bf618d2970c6970d91365637d8d948f0b1bec3c24adda5c246d2563c52515b926f656389bc95ab12c487a849915a94bae0c6812103f206d27ecc5111fb12b3604f9086959326542968992937b2b242968acc936326c44de852d136527064e089bb8a3a26ea974c5110dad4b9e08281070de14b9605d80c504154b8e0ed854aa2fb07f48be529583764a5481b52e183b606da96fc5171edd4b7628584faa5b70cdc50045fb8b0a19042fd9162a5af4a4c7f7850b07f117ee2c286410c72116411e82b50d6a17ea895c4a909f917ee2d282b50bf615ca80cc5850c820a7c31a9019032e142c8958edf0655406696b9018a5b30cdc6f652d78c820a7c04f823d057113b624e84eca5ab024c15b52d38e9a1bc280cc29f0b0a190431c863508b240641fc52d19f8244bc967c4a707f54a262f583371b2d106620c87369f7b1bbc7de819725114b362f385eb14e54b2e14792caa08f065c2804d99a08e3662965c3d90c4d4b2605c80b706814a2637792890a014b1e1b591dca58b101486752c38af6188256dc49b09322b6a960c2d706814afe29b8fc0a37f21f48df52bd8e0a396439e52bb851e4a3281fc7050a5a127481f873ca57302ec2a652b7867e) (q (ReplayFast.packedGroup 6 0x92aa36c7fb186a5184a368bc89e4b3c9445152258b5e50dc80992250bd94fc622b93f097eb02045fa5477a90a51daa44c5b50892391c3f583a5290f0054868548581be520e1679130a8f330ac8ccc41523314d7e21d935f18614a6e27c8ab88ccb028c2d8877b0fe2203c332861d0c3e30bca3c8ab89e4f1a74160805d001a0054003821518460c8c1778c1b0ffe391c3c5901300de30b45e48f271866112c0e6947a9e4f019c16e845b03ce4d7c8168c3101d210fc94d81c11839199634e85b105823c9c332844b0e7230cc0f38f17042a3fdc61154818d3a51eca3fc08100fe51f66118323183551ee160805d1c112ee62d88e15177151e60df8e4f08c651ec36a8c1d0382071ca3c547b88aa019c8168c23042a3c5aa3bcbc9269f09d46134e4f8d3a16c405781bf058230c43fd8c2d00ce11541b0947728f630a49a7902d18461dec3f88845101e393c33384030c3a0feaa3dc1d3039651e661984f9183551de1b084550d3a15ac20084030c3a11c4793884390d2210a9a7cc3105d2178c34e81bf0582090c9a78c1b0382072460e8c1902a603a40b8828aa69f16c405784f918660c8c611877b0fe2211440784730a5219a27adcc310b5a0b0470a806905d22ccc3cf843b087e10f46168c371866019c23a8c1d01ea3cbc6148cc7183207949a74e15800600347ad447583b6116c03384751c2a03229e7c08308721e7a70ac0e91792174c61085ad03b62ccca3b8c29269e30641da830f18564f3c70a8f7ea8ef116ca3ac75120c111d62e08c350ba6308416085ad05be1a2c3418c23010208543bd8e0d0fe221140ed845b0a96153c2b38c310d4210e423a8c2f0806472aa39ce7d17914d3e0aa90bd02163d8a7afc40316663d7c61481cb039e306c60c934f0402368c3a291029ebf115c05180ad0ea23c7c97b86990c3a18bc2388c231ebe20faa38c7390a9551a6a348c269e4b0d3c61587fb079630d23fdc7fb058a1a7c06f82ee8ff716bc162869f01be10ec3ff87fb1006391c416884520260e9c79286691c9e11cc1a683570a4a18742018c2f247e30ca9bfcc25058a037c8988c2126fe51be12e8c26a6ff3094162869f01be307c01a937ea8db0b1406f9131184251ae1358c269ed710ec2248c31186e3cbc3a890b909163daaa34c1bf28ce30740b88152a8cf0704a32d0111835518e76f8c36a8c30a04613545f8d361a746188c2505ae22caa2ec5b5069e11241d445bb8b7e16eaa2dc093037951663af80c91f5e3d5422886ca96472c7c1a38b22a5eb142c97a5457893a42d2a2ac5170855514e8228cb0a8a3514465a8409186151462058405185d45be01b8e6981b239a47a842278056089c8b7839aa89f0d3c809544d978e2edc2da8b80a813014c1cd4f47819a3d1a9bdc04d0dea1bdc1ad94089ea310149bd4bb9859e1e7a5c1c1c91b821f343ec81471ea2062a5becb7d0b6216cc5dc4b7d970616bc5be544b82fa2c820a5c14b022539867308470a8934c3409a401380260e8aa23c32d03be0c9a9ecc22d21f937be24d8def09cd0c2631d87630cde4f641ca86c50a36157c184544588d21562a21c5111ded51063af84830c8a1b1285ac3db216a139aa1fc2f90d8d50f63268da2a87700c475e93caa8731ba437685d699bb34740ae8cdca2431ba48905437983e166c61554358a961414280543391863aee75d90c8a7db1c4c2c593ec9fdf191c7f75431854a0b5c19681df0191427e21a843106da0f6484f542fa85a0a6c914542d805a06748f8542b870a0fb47b747e18b0a00a414f83071f521f841968459033a0fe2a14c29f21fa509e15c80e5014150963508b66a843508451c4ec38e561cc47615423a59a299c2f48a6aa8430dc4513541f89f236caa0ec0d901ae2e42a0dcea90bb1506622b845f0c65505e20f8eaaa82b193c7d454138c320be477c54118582092aa07cb2f281b09dc590540b9d7a01c2a04c41f0735501e2128eaaa80b073c97f540381b238daa00c21d26dd4ffe20390ce938318644e04db9818a1cac39884511b7127262f489c8a7fb053c0138258a43b19f436349c18e561cc4248921c936326c44e089c4a7f719049fcc58b0c694f6631d866f0eba4f643624fd78c12190c3ae8fd727b34f6436353398ca24ce484d53f78b1619fc31a53f581260aea9f9c2e90b3d3d8637b8f60a7e30d9c27a8400a2c33f9c8b053ef85360cb29f6c67f0bad4fae3038288a7d3035c035532d847a192c2d2442f8eba10ba2fac75f0cea17d4321932d0d894c9622f9324a7cf19fc1ca53e5850a0a1c03d831ca61b078498653e38e2619fc2ec53e189a20e6a5f0c05900b6017c5f053df80b2035c15f80b2a7bb0cb41838130a7b700ac011801d2451155e37b8556a7b30e547988de2a7af147c4ab4dcf8dfe14746e74e5989321c1472b85251cb13b1624d857b06e216741ed8ec4a0ff127483f4abb809e2aec095819d06514c462c59310a7ab19242d553d38206041c27e4f5d8a2a13026e9c5e50caa1c0c6e94487890e3d729e8c2df265145b631e916ca79f0b3412753cd8b664e42743c5b3059a3a1a898c44922614f2e066806ea7931a34348845f0ead0c5e4048855062e4f1e36c84cc9e471a4c7918694a083410435453c585ca1a4a9e1c02702554f060188086a77f03f40a353bda5ce04aa9ddc0fd03154ee622b84f90f9d) (ReplayFast.packedGroup 6 0x75c0ea81d91c4a306460d902718520ccc0a3807f031614ac7244df7837e078c0ef81e71832409c6fb8c32a9bf1e1ca6994dd80e6519a712c1d703aa30647128c1aa98b07640f181df183a531460c54db81b2536621e8e84a9a3079c0ed94d0a9af0eec6164e77898a0e9a165ce7703b2307416594d582ba534e74b8bc89cef3a5c73b807f18360754a68d4cf183939de5e48c2905a206fc73b815d184e3074131825d03b6309460f8c3301ae00d42258e849cef2f2461482d1299e30740ea81db183630cc22594d1006a307c12d8e7701ae3092a68c1db1866112c168805b037e389c06b9467a1b63092753d46b18690b2e74b81e71866112c0ef8c1b00fe06fc5e480d51d4e0b141659466a99f436ca1b54c59d22306aa1bcc25244f0d1c61450db84c6309a73bc07f037e531473b4ea78db63a9c61642cb818a02dc06180bd1792029416582d1058a308c6148c25044642940f181df03ce307460c90271866057412d8c1f006a01b43c3878f0f66223c12c8f850b5a30b41da94370bda0eec34d8c309d4f01fc73b8c89806e0ed4615466580ce032481682e105ae308c6108c250102085464480d70cca436a294c2cf086e116c22784550cd230cc6188c2f01b24f3c29484728633036474240238446308c10d8c1f00463a9c2e98319244e30b2753c2231846086c60f802b0046532c61684c51866117c797875103ce3a9c830901f01e953362e994cb88ba0ec2a63c0b1014a0af40328357298e16b46c382590d1e308c0138c1f057e00d4612806f0f0e20841d194c9183213147538f2f186553260f18154a98f02947c394c5806a52aaa61c46903ed53060ab81450386060460e54bd81de3b62a50c43906a20f82a33cc3504ce30929c9c45d0d214896615834f244909b6132826d184a1fec61a50c780223a5e1348c268023004473cc3c31859004673c8c33079a30ac8638c2128c230d407480610b660d3c22383a51052391c70888410ef6308c16f80111832075c76c932908b230c4617948d184a093606f86a11ea100466109461186a16cc1e68c2b069e39e46198447074a20a4708877b1846209c6e090c700220c3c6138c2904ea09ec0ec8c1f1d2e3092008c24d0022346a863c3cd28c230d46108c3727264d3c8635393a8c230d434e948ea18f307ca1b93929df709f46134e9785be03a403093d1186252740644c898b6616c46168efb186d094616d8c2301020b5461282e3186e016c15e80c70186037c21f869f0f5239b440787c90cce19a430f87390e7630bc619854d09c613e460d9027031500360e7805b061e00347248e4b0fd60044128400d801600346444dc38d3e037c15e82e105ba30846118dc30ef53866040821521b51ee612887b9218d200634f8e96863302042e98c2d00be170c61a80cb017602dc05c8319179203b40748ec718623074612843b0d420afca508e088633084c11685d3185a170c61a85ad019602ec01a806f1f0e1e1c3c4878f185e1fcc18c87df1002309415f901504620bbc30e94370d420d6c618841507f50c660798c31063210ec21f8c2d0ba630da18cc0ef183a03cc61880cb016e00d42d68081166652f461683191c320b241658c29186e172c2e8946718321314a5fcedf1865519e0aa92ef82164bba70cc0591c3221dca338c18a97b03cc6188035292616b411687870f1e388c44794b91842174c2e38c37186a1a6c2f683b5286d52e610982c704953a9e0798c31297a032c0758bc901e630c40778c1d2972308405c8ea7185a52fc12c4ea781de30740758bc902ba070c040805901e630c406580bb016e22bc262806b18661e1c3c8878b10ee2114a5182cb185230dc78f87510d323a9c2a554bf805602ec1d854bd887210eca5dcc2f272a30b2a5cc08102ba070c1638e190bbe10f421f8c2928c630caa5bc15702ba52d60a78c18a9670afc1485495898a5252777c1d1039a071c60c8c1b183a3bbc7928bc8a96320842478d87185a16b41d34e8d887a3a32a57c3bb1861210e23e8843087e30c2421c2c50a9e11f4618869f08e6210c33354ad83ce1d443179435a86a1532a55cc2704ba307aa54d34f183d529e41388291b8238440a3801104951ad62d685b30d2a1ad461a4ec780c23b1aa52c1c5058621daa51c081059239220b8c171184d11d605380af087610e421e843f185a30bc6198c37272a4c9423a8c24a92305dc6134eb785820b1c6128eb71845407e22987510abe152a1afc35f203d39e603080e9079a076c61583c307a630b4618834f08760f5461a949108be032415e82df05c6308c73c8c20a94306fc0e181c11832306c0ba9304a93f518461a549d84220b0421d805f01be117c22c8c33185e020ca4e8c1d038e154486d88770b6620f461a843b08de0f3c822549d810610ec02f949d1c8e39240e881cd18323bbc60d549d86ae0f54a32c3a50b6630d2792c05f184a037c01a806f0f0e3c9461082c1290a30dc22f8459186630bc82b93fd83a20734a328c189e4b309406f803500de1e1c4108f250b5a4dfc61b845f08b230cc6179351098a30640b993fc9e4b390461784591e4a30daa4dc0e90daa2f24a4cc0352925525e01a8f86a92b055460c52279e5e489a9afc44726be30caa49c0d900dd52461e68c2b069e30dc3fd869b184a09c4912548f984a523613d8c269dab037c76a548b8b66))))) (q (q (q (ReplayFast.packedGroup 6 0x17360148021001610dc21f83fb1d3e30c2295c44904da2f249bf82670ee616bc61a42c7821a042c0138b3304b20b1c61683a78b9a175437842c796660434085802704b20f8c61b85ad0212306c054839d058e3a5c5e48be5074e0734619845708a230bc618852b26fd2f9622480f7028e30c42268451185e30cc1ab8ebb07490e9e59983e31d2e2f2461b84490b5a01fc3b942c796660434085802704b20f8c61b8021001603241638bc904da03b461842c78042002c06480cb16660434085802704b20f8c61b84490b5a042460d807f01521dcc010800b019207340e08c33183a1b54827937e8153009c59982bd01523e4c61b8259058e3064085810d07c50b1e15e802100160b1c7c98c37004e02a412c8681019219fc2d690b9185a02c405680f717ca4c5c03c8bc928ca04fc0ae83a7184e3074415825d0f22526c60f546580163e14619854b0ac6157c86d80f4a62f002c68d81451866152c2b194d518392f9615e800b058e3e4c61b80270152096434085c30cfe16b485c8c2d01620294014801b0f7a3704415878d074a39dc0048357069e30cc0378c2f185615342a58bc90c5613d427c938b27c2097c5f2511f98621b540768c1d1792057473e452b985a096412d85ad0a56307ca4b8bc8a17302a48138f93186d409e01494cc9f273e4c054501b804203b476742c781520b1c61b8f93858a519a787cc331e0f432461742c781520af40138259058e11746168459185e0d5c22f8c33015202c407b80290036008459985ad074a208c3e491dd21920f8c0888c1a858f0af401080a90052006c0138b3323ba0b1c75bc25907c7172c98b42c78052008400d91dd01520af407b80270016043425481111832100460d8c2f04b216b42e98c2d065250cc7878c328153029415e80f70052006c010800b18420b3c16682c1058e30dc6148c2518463ac461880a920a203247638c1d179247741918c1b07c6443c7578c1f20361a4c348803518661d342a88eb7021a12a460c840102ba30bc035931921913ade2d680b1014a2ccc3788f63185a3e1c8678c2f080642e21f1cc21058e308c1668c29064602a41678c3700160f8c61983e58ea252b4254854c87c730841638c23059e30dc3178c2f0c3a0b346148323183600847588c31016203dc27290c90fa220cc1f283e306ae4114055c3b5185902a661082cf186e1164617845d185a0d5c22f8c3300420b1c61182c1184a0b3461480b1015602a407b8029003647741918c1b21921f2c723910f183e08443b88035179209fca324eb1859e30dc00584531d6d3a763a986e50c653a360e38e8c8a5316c4167824b0fe2211440785288f730b3c26285b50f713a2621f8449186222cc6164e79887e0b447244e518b660a0461a4e1785b239426fbc7f11c4620ac3c383a5001201c2466c1731c7514ae13f8f92848f308c011c0811c11004670890be801737dc6188147001610f461980110a562f22005c00b179200464668e788017004460e8df71862051c0118c21048e01fc001800b183607740ef8c191852057474e8f1c848f004460e8df71862051c1238023184206fc295879f18660b3461481e303be447c60c8c1b204e39f45c1878c802337dc6188147048e008c61081bf002207540ec8bc918363ac4614414781b203740a34247919a30b412383c31791091e744802318420b341238c29223e385ca624e898b5a233461681bf076a30ac01b8e8501064e5461748cd804630844668c1903c630a41668df71862075c60e80dd1d122f2421d88570b6a30dc6fb8c31119a30640eb8c1d01ba10ec0ee8c1b00fe06fc0118c2100ba078c61482cd10ee20f40f28c330aa23a245e4846f08063a3434c80b310ce031406185ad0d2a1ce429884e309ca30bc74287cf006e30aa744cdf7186210ec4668c1903ba306c03f81bf0046308402e81d7183a03740f18c29059a39247238f06919b37dc618843b0046308402e81bf119a307406e8e89098a30cc0f381e11852306c81382cd061e01fc72487c11c8e05745e48f0787aa0f3461a8f0718553a266fb8c31119a307406e843b0046308402e81bf299e30a40ef8c1b00fe527c744802318420b046128df71862233460e843b01ba22bca46549f9bee30c44668c1d087603744578bc90046527c61054cf9bee30c44668c1d087603744578bc900463084166800d293f16cca4f48cd9bee30c421d8023184200440ea81db03b22f2460d8c331852036426288cca91b52345e44df79bee0f4c5e45035861e4432743d461179137de6fb8e4587a230d26fbc023184240d46fb80d5183a075c60c81db1866076461494d7061e16cc2628e87002a39126fbd035004630840df83bb185a16cc9c882cd1852447c6fb8e179c2e39f288fc1d903c630740ae8c1897730b3c5dc5035814e14ac619844729ad14ae0118c21037e07940f381db183214ac6144e259e721002295d11f1839008e0df8023183a431c0ea81db03b22f2460d8c33185201fc613826304ba309460f80d7058600d4a6c852a8047008ca69452b98620eec61684471d09008e011815d1832309c1318c2503c6489a011d46700460b2e06d80d7028f30748638bc88047309c134802317925374a688c330f160164a6f87c70f66533c2958c1c8047537c3d981bf03c6077c6fb8c19204e30b41658147186e008c81a452b837e) (ReplayFast.packedGroup 6 0x27dc1408bc911d6002c3cf8c25116630c40a38bf51bc2308a3cfc281179227dc42185ad01520b2c70a879e9bc30c8c60d807f0f3d23ae16b82dd184a308c1658bf4850319940868c19286a3a5c005884313ee043460c90c7183a070c70c901b1862051c2d68b33184e09ec13a8281184a307c61a88eb290201fc61b8c1b0b9e17246f04e198b5a0b5c12b82dd184a308461182cb1c3150d6614830f1d2f3a5c61049f78cca043460c83bb186210fc21e8c37186627dc6109391861e4c5e76f8c289d53043460c802100163cc40798c291d520c3c61048438052210c1d850c98d321a7c78f8c36a05300dc0a38e6908e230bc20190c0a04f1e3473e4ebb8646308a5dcc0a91b0e308c0408e849087043460c8027018e10dc22d844f08ba09646198c31186e30840e8814707862f245dc83c1186919960868c1900b602a4332843708b61154227845d186630bc6188c3703a2020c0a387a9108a0ed41e08c2b186a1a6c7a846658cca37043c683c317923aec6108843184a0ed4793cf7f18553c461658e7c93ef10fc4fb48438016210c16a8e8913ed3aee1e18bc90cca37043c687bb1c2202a47278ebb184a029c4214ebb8152203e407806e9c9f3df4407c007049119960868c190052002c5998f1118523aec05180af03a2070c0e48c33183a306c863810f02222f247278c210762203c7b18c310daa30dc1de86651869203e4218c25015200a40058b33076216b47b1824f186e1fc434f8845101e11cc334854f28e1393e1708e4e9d773c44614810d183202a407b8029004205141e183b1179216b40ae83b507760f0460e8c2b186230d48288037028e11d475d4f11821a306405480f7005200840e78145076216b41e18bc902ba0ed41dd83c1183a30ac6188c3508ea00dc0a388431d773aec6128c210d42174c74286c912813aee70a87e69087043460c805b015200a475d82d505ae0b4c6108c291846073c04088431c92051ca574ebb821a306405480f70042002c0648ec7019603bc5e48c1d02ba070c0a287c11b82000c8144e4f8042002c064810d183200a459981d1038607246198c1d18363db408783a7076136fe86d8c2093ef409c61b48438fd63c4485f45c588b6115461984e5185d0cbe3e587eb042a0b1e1878248821b0b1c0868c3705be0b94084832e821b0b1c0868c2502120b5c169832f82160cba086c5c5185a043461082c7018e00a412b83b08b8b043461085c5179201640848c1b058e0b8461482db18460b2c07b84491c411716163810d18420b844218c288b7b0b2c2da88eb2951043616580a9021a10fc2248c31185a0ecc1df83bd18562f2461a869d088b35fc7bf410d80ba0b2c2de82c70212306c03f810d021602a401487a71c22111461485c51792210e86385cd868e30722e2c5bd00ba042460d807f0152392416380c700521714a448c2c8b8b0ec42d6879e888b0b2c06380b905ba52046118c35042a51848688bc9088a30b22dec2c7018e02e40848c1b021a042c05480290042028c05781cd0382072c6198c1d18523cbc86382e1186e2f246108445226230b2222c00b1666199461a8dbf07610b1e086810b005200840058b33058e30844fb80c90196432461b8445185e16f461685c5183a03c4a5e8c250b9a0ec47278dbf18691736010800b13ee03242e28c1d0daa432461b94bd184a1a7c21f80cb058e30840848c1b00fe51ea2e2c5bd185a111461790c9186e008400589f70192032c1638f270b8a112c21f8e891d7617346198c31184a162c30e83bd10864f8c74f849120c53c9e2de8c2d088a2f965f28c2e8b8b042460d81c10b7a30b42228c2f0b8a2f962d693948b8b0b1c610805d0212306c03f80a90042002c4fb80c901961e9c43480b30f9a16f46168445185e432461b8be51852043408580f700522ccc5fa8c230316138c200861d0c62199c378945f186a17141d845bda19230dc010800b13ee032406582c71842042460d80a90b6a11247934445a19230dc010800b13ee032406582c71842042460d80a9088a16f461685b51e4f3c9c60e81c127213c9e0658e2da18e44c45e445bda62e1ce48648c37088a008400589f70192032c5f28c29058e308402e81091836043408580a900522ccc1d885ad0e261bc42de8c3528be38b433481c1113e30743f594bd04963c9c6125317a19230dc22283d90042002c4fb80c901960b1c61081091836043405480f7262e50d461950c9a192002c5f2834118514c5e02e807f290d4326010800b13ee03240658be518520b1c610805d0212306c03f810d021602a407b802916661d343a886f11866073498b8c2f0886432298bc62d217127de4fb9316a90f0734864c0b30f9a43224fbc2c70212043400581471f2630c4228844d0a0627dc5e480d5119a30724fbcc1b028e30c42268c2f08a230cc272844f186e431c60e81b501b630944fb827f0bb527de61081471862113c61685b513ed4c5ea348437058e308402e8109183601fc05480b30f4e39243e68e111c8e4c5c61b948d08aa30b42da9487086e0e92a46c109183601fc0548437058e308402e80b30f9a4c5c61b8e491c8e03dc61790c91866116c61685b506ae0e9298bc0f708be116478750b988020fec28484fc9f27008400580cb028e03242298c3093fb27f41d44ebb88921114a5d4be582120cc42eac10b0651)) (q (ReplayFast.packedGroup 6 0x444087802716661994295826d17920a0461690db26fd199675b8c3684db0a041368c2c8b8f117ca3a45bd88ae507a295c33b18660ea41978c1b021a306402d80a90042002c6188f8108a2307406481c30abe151427c8c2f010621dc3c3911e8753008400580cb028e03242288c3086770cec610810d183207441408c2d098a02a486d8c25184e0b2c134825d1792307c01a806f0f222ee4742882b0b5a2f7a19dc33b183a14ac6128281185a171c61b85b5021a30640548c27075203542de43a983a21314007433b8b8e30dc2958c25065e306c1408c2d021a306407b819307520b5c614830f0676203468d43a98a5630940778281185a171c61b85b5021a30640e884c5065e306c054802100160ea40a38c3126d630bc461820302ae529a2e3c52b184a043460c81d1050230b4262832f183602a407b800b05b23e4c1f288250b8e055c60e80ef0326080a1f2c32f183600a41f245c78a56309416c8f93021a30640e88281185a131405480f7104a05749d485bd84f62f2229ac5b5001d14ae16583a9821a30640e88281185a13141978c1b015200a400785b50b6630dc61a83a907cb02040418c23185e1164317819d08010ea60868c19015207446138281185a131407b882502ae1c9c18e400f9f1e003c1d4432f850230b40868c1900b602a403f81c90a5630843328c2507ca0b2c2d6832f1866131422387a9105627f2197c5c7185219946128021059614d41f285bd186e14ac0868185263a0a04616802900361d441978441087630bc6188f6b0bba1acc68c8772865f16f461b85c718521d443328c25065e008400582cb0a6a03240868c19039201fc02d80a901ee39b43e4818b09c64ae22e3c6650b8e3092332c5bd186e14ac610810d1832072403f8281185a02a407b802100160b647c9853501923b1c07780f317923074618815d08761b6c3e09391186514d62de8c37021a30640e4807f050230b402d80a9086e116422f87a9185e30cc415853487cb16f461b810d1832072403f8281185a016c0548c2505961ee43d4882b07ca116422f8c2f186614d61ab84c507450f960c28029003600843b98281185a043460c800b030a16f461b8c25065e19942958c21061e30a41f28c33098a008406482cb039202a403f805b0f721ea44358e6d0f9203dc01487f50e7214d427184e5185e18bc20047f5a5da18bc78343e580420324014801b219647741f2832c8f73043460c852b184219941878c29184a0cbc2de8c37030a0a046168029003600840058437088e11040648c33185e432c3178773a3ba0cb2332cc25065e14ac6108281185a043460c80210016171c6148665086e10ec9af80c90daa2f244528c1c8ccb30942e38c29059616f461b810d1832072403f8281185a02a407b80210016392c2628c3308be3cbc78f87512196407c31d854b20c203d42b094610d9d171e19782cb0a5630843328281185a043460c8021001610dc21d80c9186203b436a8bc9198e3072197c2cb0b7a30dc2958c21021a30640e48281185a02a407b80290016031c17282df1852308c19786650316111c220843b09c630cc6178c3108021a1c2af87f48b7b14ac610810d183207241408c2d015216d422485bd0ee6309416585c7061e23ac61447738b7a031c1408c2d0a5630840868c19039203dc00582d305ae308c6148215061e1ee446585c718661fa40a387c9186243c40c545bd850230b42958c210b6a043460c80f70042002c2de80cb028e03246188451089a30cca198c2e8b7b0a0461684490a5630842da810d1832072403f805b01521e9c3d48e111056171c3b98c250b7a43445e48015000e0ea409f8e268ee7043460c852b1842309c1408c2d08920724054807f00b61e9c70885b504de434c60f45c7850230b4224810d18320724054807f0a5630842da87e68a57009c29585c705963094333c2d504b1171e2958667021a30640e4807f050230b405485c7186e309c1358269186a2f242d787728b8f14ac01385c68ccf0a046168027089230dc2e3c2e304b117163a892b88a57061408682810a5651ac2e2452b8a5630c40c285c705c2199c0868c19039201fc1408c2d00b602a407b80210016114c99480c9183a447c076878717921ecc43b815d088e51943a88c328a5706142e382e10cce16b40868c19039201fc1408c2d00b602a421d852b0f5230dc415879f9cee52fa333c281021a0b2c7c98c2504ce17122e3c5c71d4d19960868c1900fe072407b80a900b639b43e48f348b8f06141408c2d021a008400585e30b8a0b8c2e384370876032461886d501e650dc60e45c7821a0a040c285e30b8a0b8c7c985ad021a30640e4807f050230b40548c2704d21dcc5e445c5a63a50e42eb86eb02250a060868c1900b602a45998665108616b44fb82811842174c2e38c37186a1e7c60d807f039237843d388690b8a30a486d8c250d3a0cdc33445c5821a306402d89f71666210c1408c210f3e306c0e480a900fe37843d388691cda1f242e38c350ba630dc2d680f70052006c010800b28be47741d384a9031619a433385c50c3a2ae439c854d1e1d378642182811842095c010800b0196051c064844f18611e7e0878111074d0a061408bc9108616b4332810d18320c3c3cf8c290146072409d8c1b0646308c785877a8f3f043460c8665061e30a405488430b5a) (q (ReplayFast.packedGroup 6 0x1b6e2278bc9191201ba294c2cf089e2f2400580c7086e1b6c42b8c2d1166116c22a8c31186630bc34d93cf0a5207340e9821518363aec61446db889e09b45e44147889e2f24005810d05b230c40648147086e117422c845f185a30bc6198e41010620a47238e111f0e00d460f825b184241543bd8c2918460c8c18f910e8d670b14724444fa91e4d3c2278c37183e3a5ca308c350596084478b444f80c21acc61880ed00161b6c22780c9218e1dcc60e46db8d6630c407690c7183a018400586db186e114c064877385ca489a36dcc2d0d6630c4a308c350d3a4d3c1e492248d673a5c006800b0d66435460c46b5858210ec2d98ed51082391c3f58f288d670b041659461186a431c60e81c3078630b421d93cc8ccb10ec7824631985a30843598c1f0cca30dca4287fb0c611ace160805f028e10dc006800b28ee30dc22c845f185e30cc041835727fa392472394950745199616082e908b230bc22f8c330106051c21b80c7001652745e480351e4a3a140e38c1c8bc30ba461b845f1866083c02f8147086e086c1118c1f18464164063800b1ddd173661286a10596117422a8c37185e096410d8223183e40f461145a980b2020c162843710023a14822802f06b236f22a3c3b518564e541e08037185e30d486d8c250d4239a21f2c0cb00dd0ea6711882121a20054809433b88c60b2c7ad432f986a170461b42d58b0a16a2169cefb18690a060b9814e84db035460e826d0302309a13cc827105637043c88f591f0909b60a38c31001603540cace3b183905c61e28c2a82932f2406a8c1d029205c4006800b029d052606a8c1d028e30c40058c190292055c71d41498596309416a8c2105ae30a418782d9186e16c41698c230ef6388c3c387ed1b82028c7ac81448223071c82b410d81e6385a008cc1d179205740089317014e02bc03280a98bbe3082008c00b00220b647664011983a30949138c1d17920044086800b01510436005847c81531d4421b854a80230b8c1728c21198e30a2006cb3300520a04616832f1836043c088800d086e11242238441087630dc6198c2f186213e420083f90c5a1bc43a58481220500361978c1b021a306405480f70042002c19d8c33032a00340088c3707ca117c064814918621b5476d80ed183a30945e4815d20c90526006833b1866004461b83e5075206541368c21050230b40868c19015203dc0a48c1d038622bc0078825179239449d44149801a004461b83e5067630cc1d4819504da30841408c2d021a306402d80a90042431c9928bc9184a1e8c0a48829105638443c88e4f027639f20a4c281185a09b46108021002230dc19d8c33264a30948638bc9223616cc61a85ad021a3064054805b032a00341d483e50f46073c6148f1f0d56002c22f80c9065e306c0149351074630bc00a84f91ebe0fe2008c00d067630cc1408c2d04da30842da83a9032a043460c80a9001e070c7168c1c801b06541368c21050230b40868c19015209e400885cd186e16d40068c2905ae0b746128c231b861dec61887f11056416ca2e8c2f0a8e30aa008c0c7032a09b4610833b18660a04616810d183203dc0518147059630c46128ea905b20b4c0a48c3718461eec2da80108b9b06541368c21021a306405480f705ca0b7c6148c23039e0c3c75f4279832a09b4610833b18660cbc60d810d183202a407b84f9185e020c13c85cd186e0b9461481cf1d41173613c832f18360cec61984f9185e138c0ca826d18420a04616810d183202a42da800d1d6a30a430f82dd184509e60638195067630cc0868c1901ee028c0a382cb1862309475482d905a6052461b8c230f6a20bc359419584da308419d8c33050230b40058195028e0b2c1d48c31184a031c2af8ea905b20b4c2a28c37184616d485f87ef0d6506561408c2d021a30641368c21067630cc1978c1b01ee008413c81c3039e050c60e8c29218e158c2e38bc90b7a30dc61785b506ae06547c08c31290a228c6128827209e370497294c1184d06562b180b9018e36cc0ca913e84f309b46108281185a09e461485cd05ae0b741728c25184630dc0408215245d17362e683e50bc230da2e6c10d183209b461085cd027e09e46148281185a016c0548e490f1619941368c21065e306c0548bf51d7519962d98e7d0c633a1c61a45cd84f230a41408c2d021a30641368c21067630cc05480f70042002c2e68631186e0f9422f901f0b8e1d4479787c10cca307435a93a91ca203d213cc281185a043460c826d1842016c054830f0c6230dc1f28e490f161fac33285b3186a44344078279183d1996054826d0fce308213cc279179118c62e6826d18420a0461680a90b6a1f9c2f0c281185a09b461085b50c9e0cec619832f183600a4010800b0102020c48b8c23185e115c27c840101924ae431885e08b9b09b4610833b18660cbc60d8281185a00a400580c70b9a02040418c23185e0b7c27c8401186e153431885b50bc2245a2e6c26d1842043460c805b015239243f585cd186e0b7c7058c228b9b0a0461680a90b6a093a136c26d05aa30941708c290cca1732359c32f18360a0461684e309f2233c617466584da0b6c611808101520b5461282cb021a306402d82e11852073c3d4883305c630dc063833b18660cbc60d8281185a158c2de8db3185e138c467452b82ae38e2136c32f1836) (ReplayFast.packedGroup 6 0xc8476f80ab046630da055c0250daa0cec60c81d11866072460d844f17922ccc2a38f6d074d003e00782db0f0e1fcc19d8c190392306c054800d184251fc13c8c250646308ca55802f842652ca007c0a9001a3084a3f8279184a0094065844f17920164713802f006e00d410a8c2a801b113c5e4800d183e084401280cb0152003c3c38e23049202ac3f982cb184a52cc611824b06763064a3f83231d02072460d40ab801a307c108800f0f0e388c12480a9004a032c2278bc900b204eca3f8876801f003460f844f179200d40b8400d8676306401280b5089e2f24006819502ba307436a832f0f0e0b4c615800f0fe21fac41580ab0102020c6119401185d02ae2278bc9004a0cec60c815d183a1b541698c2b019601647248251076a30b478c9492801f009419d8c19089e2f240ca815d183a1b54197878705a630ac1af8249027604fc00780aa86bf113c5e4800729250cbe054844f17920cec60c8195004a032c02c8e2328fe21dc09d81c91c1651f20cac2cb184a02a419d8c19004a113c5e4947f032a07440e18c33183a1b5416d87870f22388c422832f185a5214a31432f804a0cec60c81c3183a1b540e88c330392306c05480bb016a113c5e4800d06be30ac81486a10d3e0cbc864435f80a60d64016820f049616b478942db804a032c2279472832b065401242cb815251fc13cc33b183200940778c1d03860656065844f1792016445640a98676306401280cb089e2f2461481cf032a30940778c1d02ba02a40ca9466842b307c10d8025017202d42278bc9001a09642d6802d26060d646178e3d185906561a18c2882e30f9401240bf84360d7a007c0250196113c5e48059001e05c461887a30006524a012c21500160cec60c81d1038630cc60e852b004a30b405f81951842085419d8c19039e30a403381d118663cbc61b827918621a7c16082cb1afe0b6a19dc00d0016055216dc44f17923c4405f4215842a009461680bf032a3084160844f17920b2c16d8c2b006e3a1470a808317c90b6e19d8c23042a00946168067017e065461082c1089e2f24165805900160b6c7248083185e115406482df186e0ea42d68e1487530094616819518420edc48b85b118690cee10a80bf032a3084160844f17920b2c02c80811c920b6e2278bc904f230c43c582d31856009405542d3806e524a13cc02529ad08560128c2d295e113c5e480af004a30b405f8195184210e4617833b27290096006800b042a02bc0129491029d08560ca8c21042a30c40b880bf0582113c5e482cb10ad04ee006800b02ae04eca5a425182ae0034005813d296905c62d98e44804b085461880bf032a3084160844f17920b2c60c8c27004a16b40b88c3710ae38f42238c2f1866004410a8c310ace36d42de84ef030206ec6d44171889e2f2405f819518420b041659130804b306405f819518420b042278bc9059601640128c370b6a112429a89171c1a1f9c43b8007027e32fa012cc19042a30c405f819518420b042278bc905d2002c72285e30b66245c88d8e3d1c5230bc6198011004a308c3bd8e230f0e3dfc0b84025a7a2436431780250d6e3be491f4215873a02fc0ca8c210582113c5e482cb00165214318843b186e215c2d685b3186a085461182df0192018c60c825104f2020c617861921b109e602c88771c923a143d187870fd6001c73e813f049109460e78279185108560ca8c21089e2f2405f82c108760b2c42b85b3186a16b4a428c37073a18c41288c2905ca085413c8f4b183109e6006800b166607240e881c3183630cc60e8f1f0d621aac39b81a504db13c40cf4215832a308410a80810876113c5e480bf05820b2c02c800d001621dc72487a30f0e1fac73e824902ae04fca5a4251832a308410a80810876113c5e480bf05820b2c02c800d0016094443b8e490f0e1fac73e824902ae0c3ca5a4251839e51a460c4233a6fe30b20cac19505c630dc05f823318620b84614844f17920034005946d185a151c2d681551832073c1284233832a0b6c61182e3186e02fc165844f179251ac61a869d28de307c119826d0c3a187c3ff8c2f0f164664793419580ca002c0ca8c311c6630bc169827918590b4e0ca8c3100ca002c7674279832a30c4032800b04f23b2c6194279832a30c40328e45017e113c5e4800b0192114c61b85af058a4ff471e419580ca02fc174800b28d630d406481950b9a30b43fd85e104b106562278bc9186a02fc165800d001609e461685d308b6115461b8c33185e09540aa81950b5109e62d68437089e2f2405f86a10596002c3fd8c3708be11646198c2f1c82391c41588410f223b544698e7d0a9e30740ab820a84db0afc177419583a2306205fcc25017e0b4a0a4c211006a524c0a3c2310fc61e3a05fcdbf017e002c2d885b3186e30b416c8ec8817f113c5e4814700c601940338c1904da308461680bf127a0c3c6148c2704de307c108803500de1e1c4108e230752092c61b80b10f3d02fe0a3814900ce01942f185db089e2f246168063183202fc006800b1dbe30cc1a084471cee52540e88739104e09e443381570a66153c4834149889e2f240328c2100ce30b4031826d183200340058c29059a073c42b85df0876055ca5b81951861051e6df8147186e113c5e4800b059e14a475980c9184605243bd8e230f0e1b6c616844910ad)))) (q (q (ReplayFast.packedGroup 6 0x24065fa8901144629144f384630a1e2f7c53d86f328792f7e6c788bf1092193449b91ab06da2f7a480c1ff14fa136c53d8a45120215a499a837114d22fee37a8e989203118c85489e683ff07fc28889e683ff07fc266c4db14f507fe52284cd08c615d40ff899d12022c445dccbb914f124062688a3503d6118c2a78901117e22f4463884910a61f0c507813f222205945fd839d00d2474c6e28a6906da45da5fdd11102c2059421d8119219d07fe0ff89e6899b283c52284dd133a362c45e8853027e13348888bf589a228d2266c4cd0c9e13744ce813f162229e46c588bd100a23143bf839d17ea1a8c198874d0bc617ac197831314d2090c87044cd962229e43ac90af14e2460445e880510a6133426e899c899b291419887010e2e055c09f93850626379436c84cd0b6a0c746734bf594f242743ac87eb14f6193c1979330979329e4380871b177317ac197817114d12c4658884db14f62f248588bb914e2190c32284d114d2288c51a8a450bce15e45f2c37123a61e0c2ce4bc99792190c32284d117ca29a45118a35117e0dc4424920c979329f430c848d16221d9c48d8efd0d8a39ac3278bc9148a2fd4529852d0f092fd6282857501de032422c91b909f52ee630c8b11091a1d9c48d8e6b24762ee25f2cdf514f92f7e87a8a52979303140618b110ece246c2468bb9a16e279a599c7670a1e485a588c48d0ece191c75684db14f6146c3278bb90ac6136c53d86470a361d9c48d85370a7a3ebc5298a451666127437f8a3524422c4445f88bd1092216c4298dc52006360c265836d07b2121c26e8a23133a474c202815914d2182c6994bb98f0a29f2599c50d0dee191c77b4b1192022912587c8cb1613361c1934b07960e2c2432e8b0c960f194c32a8b0696172c2c5888651161d2c0e66e8bfa95e734a4673815d18092b3624684e093fb183499649f78ca646fc85549518c7218cc16f8694927b195419d429381020a4a475c0ef0415233e6898cd302ba2fda465c2e104b1230e8c5887a8e471c8c39b48af8af2151a456c63f1b450b5631e82d4914b10ec2384857807a0ddc9d380888bc3017c2f048439de23c82366c6cd07ad1ae60f387510d7206e422f81970a9920ce21d88ae9053070c0fb46b98a16144488c46af8d721abc39b482582be4d8a2cac4750b2a375c00e812a901f1d8ca1f480d8e2614ec344875290030e2c9ea47fb981a101c60547f5987a33c23f7c65325191fae38987568fcf166c038900706f51f8e22190388fa3524c21d8dda8f8306e402481b68f773e0c9a847b9853e1f8480c91c68f533b5c97b83268f47040c0ea819e8f3f038c3ccc04901411dde3b38ff48ee7147c83384e88db7268c50a8a6514963ec452c46d592b62c0a359c53925e91aae03d8607051918c631f89508bfb17f4995461f8bd6365a2f0d44f08921dda2efc03d019e40cc0c544b58e0a488c95e900911b6056425a45cd8c820a7c15c45c788d21a8a1ccc64704760e622dec66f0ea90bd63af82f5243908fe2d182371f76425c11f45a98ce63caa2a3c3710b3914d639784348a671c7c0b087c3118d14ae17c85298c8e3bf2247c64d057511d6014801f0255113e22b904c87cb120410643a999c2329c0ad8bfe874f2b642928af286bf0784941433b8bca15e4848432f94e217a453c40bf80ca02fa16dc36d07b24b7a167c64127f60ad4327909485970a7c988427986da4cd2128c3c51eb909267e09047261a48b2123c1e70a9508ce320829f0c7108561f88f42832b193456641718c9608f48c4413b887a074c43b40f385ca408a058c157025e2f42055c10326cd02a606d86b2804b10f4069840709ca062c3e887cd10661e641ef80090111008e0ef9312802303747a6400f809a4c0a006c68d0d2a116431c400b80160044610800d18520b0ca33400d8022308486d801118420cec60c844f1792003c60e815d001602c401280cb184a03d416282bf001a30dc6118c2d1c8a361ca6385e30b5a17446178d8121ba51e2008cc2700160b3461482cf186e009405a8eb118620cec60c844f1792003c60e815d016202b40658011183e00d4035878d0f221f644228edf1866154446994c3219d004600582c104de3092007c00b004a03bc61282c318520afc61182c5186e0b0461080b1067630640068c2d001e1e1ca5884c50b8e30ca007c02501de309400582c11842526ca55400d80160afc61182c5186e0b042478c208017009405a800d001611d436a400b801a113c005802501ea003ca6b400b801a02bc19d8c19004a032c05c844f1792002c07980ef1d1230c460e8c37087a00440ae8c3318423b7c2ef8c288023003c616844f179210fc61b85d30a8d003e19d8c19004a113c21d8449088e30c436a8c37002230ca006c00d184202a419d8c19004a032c2278bc900b2003c0ab815d184e307412e86d501de307c9648c250156008c619831d027609ac1ca8c2d186a526c26286a10f0e52c4123413b804602a40068c21001e02ac012833b1832113c5e4815d183a03bc6128c2725921b540ab80cb00b20c741358395186a123c3508246804702a40068c21001e02ac012833b1832113c5e4815d183a03bc61286d502ae032c02c85631dbe081c61b869f0046308c18f937f24fa2afc61640ab889e2f2419d8c19004a057460e80ef0daa07240e88c1b1866) (ReplayFast.packedGroup 6 0x7fc52f891b148a363c463887524f6294c3d390b114e2179c5348643047e44ac4f347a783fe297c29e8a7b148a149c6c78cf3118d19ae0ff8a5f14fa2f2453e852703fe297c2aa853d1b9629ea29dc1ff14be14f453d8a450a4e1bfc38c88c710ea49ec529812714f2279c8a5851b026a44ba293c53b0a4e29a40938a790a7a29ec48d866b0bc6179c5388647265519ae3358a350a4e29a44f3812714f214f453d8c2b06da0dc48d88a228cd7279c0938a790dee1454274853b8a7a29ec0ff8a5f148a29f4292834511a1149e0ff8a5f03e6267429384d91469149e522812714f2190c0ff8a5f13ce14f453d891b095a14ec28d851d14a644ac291c60b047d11b62a984e708c60f64a2a412788da148c29388690f4e07ac093866a90d32ee429e8a7b239207fc52f88691231149e0ff8a5f03de1e9c48c846308d2288c2938555182221ba293c1ff14be149c52247a78f4e2402291c1ff14be119c3d385530a46291248ccbb90a7a29ec0ff8a5f123224761a4918e88db07fc52f846d03ea1e9c2ac412785d6049c48ccbb90a7a29ec0ff8a5f0e3e447445f886988c611a46088a22824f049c51a886909322912434c53d14f6049c51a8bb9184e29c438f88bf1092192c8eb84b08f4f2ee429e914114f519ae5dc853d14f6246448e8e490f4e21a43358c0f228224066138a7103fe297ca228900981f247448c8e491cda1e543d388690cd62ee429e8a7b03fe297c5348c0f08c611a4511871f117e30465348bb9024e28d47f391a713cd303e6138a71177207fc52f8127146a156443789e7235a02343038a23013e3152335cc2714e22ee429e8a7b03fe297c0938a3503e630b46078a2302e229a48d688a9117e171c72e866a981f26743c58e47184e29c45dc8127146a459c5348e7d0c0e01ec60b83c50776303c608836f074930b60ff8a5f0a7a29ec09385510a7530ae8d0871e984f14f453d8bb903fe297c0938a35215a22fc4248a450a76400c6e2851d022a0db45298c2703fe297c29e8a7b177242b44638875288a288c2ac8463229d30a617586590d49309e0f58c7b13cd2ee634c853d177229ea093c6990a7a29ec5dc8a450a7a29ec0ff8a5f0dfe1c6446288c70efe21d40938a23099b11a42ac83490d51049e29e8a7b0dfe279c29e8a7b0e32231c43a81ff14be13342ac81eb03e6402c093899c899b118c266478385d2118c35445fd8a36243a29ec9e703fe297c522853d14f2191c9b984df14a6267424e851d1be61e0c438453d948a07fc37989e70bfa1d74a1e8a230a7a29c452f846909ae28d424c854714d2137c325899d0e6e07cc285855914a621c428e878390aa375450745478af2474c2f287830a8d17f6522853d14e229f40ff8a5f0a4a17f453c925111b6137c43a8df3133917f60ff8a5f0a4a14f4538870313ce1d8c949864726e618548ef8a231ec2294c424885b146a37148e98d851cca0db42028a69030a32147ef86ed1f9914f64f381ff14be246c29e8a790ec6191c9b985fd1ec2294c53e8a350936147c26f8a45133a4abc507453d8a7a135c51a4c258a162fb2611c525190930863238f60983f202418a4c1d827e14ca60dc64d064a455c8ee4c199cbe363a605c70717bf147c6424bc98a4a291229ec53d09be267229eca4503fe297c5e4851b0a3a14945298a7d072a1a2429e92d113cd2f260ff8a5f179229a48b38a2308d2154c43788491b8a0db49ad4bc983fe297c0ab8df310de212480191d31b8a0454511836d13ce145c49b809f20161214588d31b037514f60ff8a5f0de614742928a5314fa14243ae8dae8a7728d452284990dfe07fc52f8919123a1c7482488bf117a231c0f981f503de2124402885310ea400c6e284cb0992127c2a9803f069e046c21d87ab10421ecc3b588770cca22dc122830121c901de03b809301e913a63af8bec899b0e2449b41ff83fe1332197c613047d07fe4f381ff0a360cbc53e853714a6291424e86ff16222ee438d88bf10b613a40c28bc9146a1bdc2868ef70a7614f448d8bdf0ac606e25efc0930556032419e832a97932f24511832f14fa291437f8761162229e438e88bf1092474c53486f513ce14445ef8ef6979307fc1978a7d0a6e294c522849d0dfe2c4453c851b0a1e204439886f70dea28d453485eb0e3a22fc42d8fe709ce0db41ec84810855204628787611b5d0d9e821871a865f2c445dc81ff0a3647645f741ff86ce279c1a181ff162229e46058a230ec229f43b28a7b065e05c453485eb141e2f245f788bf1092291429691d314a6243c51a432f94f229c419786551b2d0d9e4f38c1903fe1d8453e876514f61bec5888367069620444608bb90e350d9e0f58c191622302c0ff876114fa1d9453d86fb0e5e0d9c5298a0f179222f46c887410a5a29121b3d1eb225e44b40cb8fc125a20a6c3e083671b7930660ff87612399302e240914f03fe1cb46028a6906da0e2451a81ff0eca29ec5888a790bd61d848b48a7c980b0e2c5fac61322bd24068b38a2283ff07fc48084db180a2c4453c8a7d14f61bec38e88bf22d629c40b88a690bd62fd45118c0b1fce279c1b6809f07c9303657a82ba9817288c2878a350dee1cda5fac71d162229e42f588bf235a2fd2602cb1114f229f453d86fb0e3a22fc2688a3517bf1cd43988daf0c96288c53485eb23591a9e39f8dd10d4d)) (q (ReplayFast.packedGroup 6 0x38ec49288f500c6018400c8157004212b409883a900ce019402b87011b1622fc45e88c710921f0c46e8903093204fc66f8bdd19a631f499d82170232045c6e2834f20493a6647f815709a2241a74bc61b09b637244944e898ca21a8a2cec5790bca1672743c4dd06393a06150832c9cef190414f8fd306561b8c37681e70e6e1d1c7d44e3d864a1bc2709c6ff0e0224ca6bfc3d91b0918869d693852139169632886210d4516262c4821b0b4933d6203808a9997332c0c34c498e621cac3624b01a3f62c045264c3f80fa020c6244c3d89ea115c97e4a5f8aa238f2334c43f058a1a7c33448c19b121302455c761265d1fd637884a98952129c01646738dd635fa30fcc3d0fea30fc2058cf489e719341f242d5887e1a7c23942cf8c820b3c16a858b09e627a4337880f0c3d0b56167829f1f522ee433f88c0859f0a7c47788ab0466297c05b9447060e0b3c17c8e5f21fa368c1f79194859f0a7c4558fa90ce608cc32089e9001a0b3c16a89e294bf22ac7d486730d4e08cc14f88ef06820324193832b060e39dc0cf46738d0619cc460c4f313d122ae14f86410dda162c193944709e60d044f482e505e618dc30f8e5f14be1d8c36546a7846611647d4461f93ca27ac27989e9053e19044778637267e3ea44f186ed0dca0c9ca2385e71dfe08b487e8eaf05e6115c7aa834089e7279414f864111de1a6430f84f30dda16147e98327288e278c35389eb1156193c32a863713da0cf477f822d21fa173407280c907d60fd4a14801b033d22ae4f586fd06ce3bfc17493d88d4f1a644f2861f09e60a7c3769447064e164436f89e50c8223bc353864f0caa18dc4f6920f067a1d741ca80c90e6e13bc17b83f9012e397a353c29f0dda0c9c7e981850b0a278ca23859113ca23bc35386a505d243f41168da3200a067443d89df10b2277473284db13c11a9e198829f0c8223bc45488a710fa364489b9053045a27b487e833d05ee032490786850c6d187e2f485e51d3227aa279c2331f52116432789e5053e19044f488ef05aa278c27986a5115222ac43e88c1226e08b487e85cd261215cc07280c9067e511c902832b13d6066c74044f3846623bc1748e5f21fa012c1168dfd13d613cc70983f723b90b3e14f858b26a619fc32789ed13ae3edc19b870711b21dfc30f90fd059e0ba42f586a713d6384c26d821513c211a44ec461fa6a619fc4f6864f0c3e275c7db88d711821c1c183858b11de3a242f58e869d1323bc38d8e879b4627ac1fb8e128c3f4d4c33f89ed0c9e162c14f832709e60cc430f89ea85ab08f487e85cd05aa0394a0b4e1389e60bfc4eb8fa90c9e08cc22c829f0c8223bc4ef8e8106563b7c1728e8727ce1d745dc833f13ca27a4064870b1d12007c1ad83ef28522774116849d1d2e384c74ccd2913c53a5e2f185e514f2278a744c9df05fe3ea411984590c8223bc1fc91dd012e38b48bc85cd13b6278c116849b0bca384a743c9df13ae0f644f68fb711aa216c74389e11b0a2772743c9df07b21b5c28689db093646f44ee4e8193be0c1c0c28321211e42744f6903f13b913ce3798fa904660a7c3208fd3064e511c3a382e50e6e0d04279870f1b1a1bc273bc2f71cbe023c87e80b507ee368c8ee819d1fa5357e15493e49abb357c2628d5c9cd719042c9829d0c6939a66c386349cbf0a7c7744e5188b24d1a727c19d0952044a725c07f1d353916108948a9c7b10e406e81111da5111606b8444960329942968a3e95bf2b7c5804621880a1882716c6f71e6d38a68c08f9b2415389e09081b49c3304fc4ee4e17a3ba490a70ac755264a1d5a708c37f1469383601980d502be01b2705c4471bc12c2e04082bf1c912c1e5838b0a9bc33cb401b940a9bb71d7c95545238c96148a6eac29f267d176637486ed0bb1374611e90169b97186477e47038e06147c3a0429384260a4a354c4690d51370e300880a8fa30d3c3e847dd8ed61f741184dbf88b20fe2642c23d05f248dc6428a69057504ce014801f0265368e11a823b0059360e424907c9aff044c8844d339b22414a694c5851a3718449964d19859a0b2469f4cf385e23b02678cd8704b20b8c99f4cdd847a456a663c60d047a48da65fc10b29912a968c3870d15492bf64ad8afc819f0704067480f8c2e203a412c1c1104932260f3901e990b190c90c42c7859a0b1a62ac4471ced30de3829222986b141ca154c3381024f7a52fc0e71e2919c631d867091d3009c52f480b91d2202a3cdc1cb0f351db6220876c98631014a504c058c9a3012617c43b1e5916f63af85bc919b075c466428183ae0a02616c5132561121e32284869857162c9f14c278b0a45b260bc031279530460b793a0981f11347f94bc988b2346217ec61905f92ee631d910a94fb01949ab49198c8a2462406c761101929ee2838fb28f3f06b43cf47a383421e8a53cc63d1e7d29c603e93aa94d3039ca0344938a22124a188c31125ad297e00d8f9494a7144c7de48e991d24a82522c0d71f0d28d628492dc94471d7c91d499d8a82487a48dc64b22e924663b19212920302448bf48698c6618e422e91248f4f038c87b435f89f20d7a110c04f0441033e06781f68cd707249df453d8582522a29dc1df205909b60f08103035209b2293c1290246442211fc38b085507fe1b89160824f049c53c866b0a76178c293853d14f6) (q (ReplayFast.packedGroup 6 0x2bc62f186471b121b3a0c1c3d303052b7e56f8af08b2b16549de4f3f9f8604bc28588e9032249c279cc0b724d93cde37b84a10de1149e375852704a13cd623f849101913cc67f288d487c70f8c3644f2f86da3712795c4fb0e661bc203bcea70192362403b4f2985360ad21f1c3e30e621cac3674c7d98fa1b12793c54b1e4b07842804f2199c205745ff40538e6a1cbc363404780a6011a78cc3d914f53c5e0f380c89e2b17ac4f44f1388be0b640644f1186fe10aa787c64f26a6049a785c12300313c1e161813a928b145c4a24f058c8e481a77fc09f0a2e06e23bec13f0ef93bf6329892e926b145c49a46818d021a0c0644efb8d02433422a8f7a91df1d7c4774ef18cde1b12777c87b11264a32774c7131d961bc2773c0d91f0d2f3e0eb8152979b02ec0628202899313245e7840508162f323c1c783126d3b6e983939c9183077c8f9401980322302769c019224d3b3e00c91708feb00643fa44a9803212a2339c0190ce5088600c82209c2b006470a4da38032368a679c01919e5148e00c85229c2f006470b4869803221a22d1c0190b45149e00c85268a77006429d4c1b8032306a227c019089d3b3600c90b69d97006488445a9803216a2719c0191c65003e00c800e9d9300649b7410d80320432079c01901e53b0600c94589d7f0064a184ebb803250ba75bc019285936e600c8db88beb00642fa4eb580323f5a759c01927a13ac600c92289d5f00649b54ead80323eba754c01926490cbe00c832e9aaf00646ab4ea7803245f2750c019258d3a7e00c92f29d3b00649814479803211e2529c01914a53a6e00c8e9e9d3300648ee4e97803247c274ac019212d3a4e00c90a49c7f00647594e278032413a709c0192059376e00c90509b1300647574d5d80323e3266dc0191f59124e00c8492998300647c04cbd80323cba63ec0191e61032600c80c888fb006423e402d803200b261dc0191b1123be337829f11dd2ff6337875f1f520a7c37686e51c7e0cb41af87529797191c40548ef91de1d4a4b4c8fb1f51259628e8c1892c714dc9c492cf09fd23fe337853711e623fc77386e717720c8c9c449458032027c805893725be4dac0dd49438bd60672338c3711fce21bc454897324ce171a2dec0190cde19143af86dd0dbe0be42de8753177219c436581e705ba3a5249ac09f25be06ec1ec90fe9267193404f82b8925f1dfc9f986a4901f191c40748ef9c7e23bc5dc492987b63fc2492c0190c7619bc3af86c511ce3a743198f310dca16f248fc2f911cd210e1ed8371093643d4426884711322164961926709cd12ae01384aa833b46b48e4409180324e2c0ce8fcb07e218ec19188430c6e3cbc24580911af9245614f9123046524469a59046921b1bbc8234215842a0c8c9c542158c7e0fc410a86370b163c7a483cfcb0dd614241f88215064613fa481c019095245cc01648ff8a0a14dc37586e509f618b447948fb80323bc247ac67f26a523ce29b901c91df16449b848e78c76376a472c67f215d22c645885c691c3025484348dd8c821cda427c1931c4d1fee00c912d1f820a6c25447b583aa068410147ab8ece47da324d2ef029d13263fd8bca893f0d3c1bb448f880a139a1b3c301116908fe6e08e9283eb190431a41ef8c9208fa0a2c5071fc1030619892b2816b03f479c406588760e8a031c4bf158d015e2f480568043138c1fc40198042006426d892480430084483401980424d5400c40578dfa015a030c651024d015e328836680432384010806500c223bc02b82e9269a1c0403182870bc6184c38d88bf05d224448d6806711f5018e010934d0e021c5c4778019016a1c7445f8849030205f403140b5a69a1374010822d1b1622fc43e8701123e24a411e89110bd6367489b812722ba2452033c09f091d015e00c81810032015c0a288ef004205f49a687010e3a22fc42480638c32019480582f927ca08f4488890323a623ea02bc0190636249400c80210f6a23bc26e8181121a1264386815700ce01846c788bf118a22f446388c910921dfc4298875102a400c25881ef06da02d41eb85e304fa181c03184c91832154c24f81f50876247c48a803f00ae237408d87ab185221da05ac019030205f406080b52016125205ec84d0bca02f20f7c33503de0d2a409c81306951ed69a688ef0042006438084dd02fa06046c5890d12d223143bf87b512ca17a48208469201625123dac06700ca1ed44b185f922ce176c4a2864f24911ed69ae91ce80c7019c031851b198215446ae8cda8147028c03642178ec2497a0a2c31b0031008626e815700322434010893309be13640be8943125e363c37f8499109e22fc45e884910a6371401f88e5042e132c24f81ef028a1ed43d6811a91cb243428e893518f623ca427c9330032400c42788c71b1e0c6c4a1402191ca006600c88f50042239c268890711eb0084470c4d911fd02f62bc907480433a5c492801911c2008426e890c8043240c2a784ad1d2e018c0308d8f093222fc42484b3022a00840f5818309c1008624c8d8f117e21242598dc5007e045446388750a9e12b400c8e97017a02d40318061042e156401094030f1213843d6818304123d2408d80f901f630ec0d18cbc842f384c8244119838e07da010c06700c601845ee84c517f9006674b80bd00c60184010801902ae3a64256813117a2) (ReplayFast.packedGroup 6 0xbee3fd819708be3b7c76b832a85cf22f46c882e7024e4ddc17d42e7952e2a549eb8a930bce2a420c1c2f90bc602ac3648677263e191c367875f0e5e011c2958183008e0be42f186c90cee4c7c064818f0c8e1b3c397814b0ff60e640ed91cb07f60d6c0db912900f63cfa0c1c0c9031e193c0938183045a0bec6ca833105cd0bee52c8a3b14524a8c53742e783320cac154929483071c5c2708e7b0d5502ae02382fb08fe02ac28585e30e2e191c17c8503029614ac3fd8183153e152a0c1c1e70a5102ae2f1852b05f62a3438b8647008e0be4281847f08c612bc54f80ab06622c046e688d114c902ae32382f908fe032414b82b703320cac1938155015606ac0d186e30e6e1adc173825d03061382257ca8d0e3a22fc42485e30e2e011c17c84630a56063c2ec875f256e0cfc374832b0eae12bc28d8db5036a373408a8f8e8bb3011c0618a8d0e3a22fc42485e30e2e191c17c850308fe118c295869700a614a44608115160237347c74529831e1c5c2f18199065612bc0dd81b903f240da281d3e5081f361c15a43998a1627bc1ae42fb88fe011c17d835d85f21c5c2f180c90cf2095c14b8eab0bb24f941d6832d0326368a17dcbcb2286178c023814b05f2063c1ae833103ce07643fd813507320beca23828f055206e4029864f0e3a365445f8895081d0bee37786ed1d320eb417d439986ba079c023814b0ff60cc40c783d305f2191c15a828f0bc62f2c8a1828d0e3a22fc44a83990c9e3654207c1271452368452c43998bc61c5c18e804705f2014c73d435d808e063c2f1847f02960ca474b86ef0dc61ba437683ad0bae1adc61283fd05f70f141b5414b81320e62023c647008e02e405b80bb09222bc4397875f0682052c4808097086a10c41bf8ebb0801052e02380bb092202dc578875f0bc60bec29480b90d921a5c209840f0a96052c03c864f06821cbc09a880b0a060aa407a895706ba27b24abc6c9225206041d694cd0515140e02380bb092202dc578875f0bc60bec29480b90d921a5c2a5814b00f21cbc28189ec90170c9c19586ef060e257a281c4130a521b24327871727ca174c894835d8f0a0e6c1ae84fb1601052e0478398808f011c0a586470bc611fc17c94131ac21cbc215843106fe0e3423f85e305f21b2433b80c5018e191c51183410e2e3ac4257cd871abd011e2f1814b08fe191c51180c70e2e0be42958413081e1b3c3648ae100f61cbc327867708be117422c8259243644a49f2836d008e0e6c1ae822d0e3a13ec7af89ed117e22f44de887d1b22276c25789568297178c20986470296202c3af941313e21c7445f889510fa0be4363864f05ea1c5c5708f5904b20a3c9f2822d13b627644f391130c4615fc4ff441382e23014642414b85f2178c0a5840f09061b243238c1b02960be42f1840f09061b2432794130e5e140c11a823b082627b2281c14b0e2e0c7417c85e3081e120c364864f28261cbc29582070c8e4f9415d828d04aa0274209898b1a220f344f1859b1a3d104e24186471b2a1e14198851b033204d4788802c881f178c38b82f90c8e0c748fc822d13da104c6fa414b8bc61c5c17c864702962b847ac8297081e09649f2822d24361c74209c8bf10fa276c4ec89e72226278a207c64705f2052c7ac829701920a3c57085e30a56103c11d84130c9e27b48a1871d117a364445f88950f0a146c09a850312ae4a344f345038336140a209c40f0c8e0be40a58f59052e03242f1852b0d92014c20989ed1b46066419883fb13de163658088d08827178c2c683ad0bfe50e4373930d078a4bea207c64705f2052c7ac82970192178c29586ab0576028400f83fb081e193c0bb818113da36543c283310a3607a40cd8b00881f450c38e88bf117a36444f6883710fa178c17c805313de1b24231864705760214295841313b627644f39113081e0f6c4fa49ef8336393c27f86ef2619104e41b89d90826166c4f989f90da227ba727c19b0a01052e17c86470bc6120c364814b18374bdc34b8ed70332030c1958327033e384460d414ba8261cbc241807b0c8e3a4c98f80c9029608ec74c9447261a0aa409a84308297178c241807b1d260be4364864f0a56191c3558287057609542e9809d22523a64016817d02ee0db4727814b092e26f44f64e9389063a4a570c01d046a4cda551c33f033300a400d8eb11d2e0a5c0cc80c8953f1d7c32385e31b123ab4363467b88fe19ec36449b58bce26d24f8c7010dfa27c2546c6fd15190e9e1d3851f15c12a5e54f85e715452a5654b85e715293aae2f185db0d92095c79a4e9386fe0eb48944e83809e00b2546c6ff0e022a3266ec1931aae06ec19681b70226024c2b88e831d25321632382f919ba08f464282bb0ebe3aaa642c64719093d667ac82b49e33146c78c4faf8a6e0c8488b49579b2a255c19b8f9d152928d61c2842b146a150c09a4fad81ce46520a5c19902953e6e37d873e9797178c5e54f95820239c27c9d4cb1e9e1d4a7c7ca3f200628ba7c6c64b065d06f6025804f03793e0e33d86c49f030e3c5fac64b17e93dee74a85a68b47192c2d14f6d8172031c24a4eab94d23aaa7b5d4cb0d893aae75580e5261d3d7e38e88bf109212e44ed49bd9bea1e1445f8fe313793d6e91f81349eb3465415b447b891611ec0644f559bae4b9a281c4a90a053d3617c829f2131)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc8a585fd14a116360238719117e21f42c6836d215629022c6c0470e32231c43a88bf112a21f45208993147e420c2bd81f3229608b428d8781121e1e1458081f1937a16320a1cf8113c61c5c023813d13e2279c18e8a8d0e32231444389f3117e225443e908321563e7c02089dd0742134410386971a4e0f441ea8d2317d60c640df814302a6330a0b1c13f183a058c0f681f11d090e862bf865f074216da4f9c57f0cc24d224f8c13d13c926f63af8c2085ab037c16a498b8dfe2a924afc0cd2781089e10d82269067035441945d18dd21742295c6190a55255e2858fda928702ec6dc48e9805223a249ac07f187d24062518c2c909f05e40d784bd025d1f9e01a87e68f7703f45c143178e1a0c5a2fdc0370f7514ce06d94a48023071c0084227803a089a012c1cd004913363209428871f19042fd413d8e8e181c26681398e2e0c7402384d10e3e231c43a8127241228144c68a0903e649ec50384a102723d741b6838f1b4a282a09ccd270e3e231c3e18115035a0684299816718de342c09c813d182e4c640c544cd82e2011c38b831d0e8e1c7c46288bf10fa133426886070a2a049c4058ce5109e266409f8a40909f0be432390830b3e08b4327828d07a61b22266c717063a011c30384d10e3e231c43a88c50efe22fc44a887d0e8e145409384af0af642ac841836d045a1e044058ce5109e267c4c784cd132d213e09f8785148d202e9c38eda8f0b28649348a3e8f0324cc96592de8e8f1c5c3a3860709c214ac3a380470c0e279c0b889e30e3e231438b831d09c22e944f489db12862764287864d1dfa3bdc4f64747808e181c38b831d09a2081c6938697a2b227821f2c64d013e0f92312c25705e20a0a1f2c37f07c91766a2392028ba31bbc7d793888a4f01441cd4503827e4f1c6f244cb867e0dee19e80c882430cfc98687ea81573db403b4047808e178c38b80ab047a4214996817117ea192c37586ed1d2a140c5878193065a0a941bd807b0242213c978828886f71c5c18e925284ab08f4842817117ea192c28182f104b2494a023c04704aa02ac2938a8f09a228dc1bd871d117e212442d8a470c4a400c8e981151fba28921bdc04714d6095602394230a4e13742f58a0b14821bfc29380ab0a2226646c788bf117a2124429813f09a228c424c9003024e132c08a83990a3629bc8f2871306f61a2c88b88c108f908ae12a822a8a4f011c2938a110a4e17ac50545278a4e17442ec80ab008e1a5a355c36d12691a5e38084d914c228dc38e88bf118e212442d88750c4a19e408a9003148d19e62858c7b1fb607ac04c85550a361fea312cadb096612c408a836d06e2289449a8a548bb317440238a6a8ba317ac2938a5b015617ac5208d8f117e231c424885b10ea136451884991b8a400c1b681150ba2293c63d8fdd03d6511450f45d18a3a24d44b98a1e8b97287c8448a4e8a4f1c5c27080470a4e02ac380871d118e21d42c6ca61133e291c294c1f30aaa259428d890f14a9149e05587170bd61384257c99914b607cc5208c1912ca146c4878a4e87c7194c61b43998ca64dda1c0c53706f720343b091e50d163b3217ecae70bce2bb2115c29b045502ae17e85e913ca05c405542fd808e27a200bc017103e0dea17dca9d0bce2a82128c3710f0102ae0238f1513c501de2298692808f178c05587170c8e011c17c80770d9e1b240c1875f0a0608ec11a825105fa136418e864f0a563a7c17d83810a8604d45808d6f1ae235943c284051451094661d872f0732375c37b83070e2a1bc203bc2f90156011c32387170bc601dc0a58503046a30ec12884d9063a0f4c1458d8711960adc0d3832a80ef178c32380ab05f2120c2488f591b0e01dc1aec3d3051501de023871700ed0b9e0ef8746815702ac241931f05f2178c0238ee31ac2144c3238389086a025c064809d179614ac2898135146a3a6498640ab85f2178c1ae86c90cee191c367872f0a562f2c02382e702960f8c2f1823501563a7c61d8ecb075a0e041eb836b04be0ff4890824887c7011c2f1835d05ce2f2c8a1814b05f21b2432786470a561c5c37b82b527ca0a3c14d85d30b96174474f8c3b0de20e0475083d90e3a22fc44a8625024d0b9e17c85e306ba1b2433b864f0c8e1b3c3978bcb008e1c5c173823b046a30ec26c831d07320c1c1f1828b00f206641988d9513d90e6626c812b005a0e0400c435d88fe12442f1852b008e0e640a5852718420d7435b84af053608d412a8305045512be2f18e9f18760eb41c0836b287251221ccc0470c8e124417c8ae1073211fc7ac84af052e3cd40f3832317f20cc42f18bcb0a5616344f644af847630ec0cc8da31d960eb41c0836b24ae136455d814487330be432387170bc60b9e8fc807789b20c72023c5e3008e01dc17382fd8906065417c941321321b246b0875f1dad0b9e03b8047090624dc1bf8bcb032a178c28b82f900ce358411a80ab1b4502fe7ce8ade815700a400d8d57259200a400d819903260c1c70b832d03b20aa40dc4077808e191c38b85e305f2052c0c180ab017202dc05d84910126270403c82fd00ee2bc415d82b7063a1cbc3af8341046a0a2c9768d570ba2174c01483d7252a0c9405f418385f2191c0b8823d0a0502ae023814b0bc614ac17c86470e2e02ac36786c90ebe193c0c18503045a0bec90d82e70e39) (ReplayFast.packedGroup 6 0x2fe25f4c3930706355a5f1ce990a2a30ec01684bf19b92f861508e9e95ff23143bf88bf106e2bfa5eed07311352f2e266804d0b992e0e0f080c895ff22842e383d90c9e3f3a4fcc7a913f12bf605b925a95f3024c8f34aed8b763d8c1eb4aa1816e47b2477ceef21051a1e14f8aa111dd1a16343868501910956323825495cf1944570c3db23812b7e1ed90a08ce71bb43394adb8bc629e402348b191625112568c51d15fd1c7e38f8ac0957743bc5f1430384b2232c1814aa586e23662550c6e517712a7e3af8ff4953b0e440a24a978c6a18dc2c883f8952b4eb43ab4a93899a01242e64a919f4e04e2547ca9d0bd22a6a51ac61928811eae30c87aa93f707cc4fd4a0f8c8a120c4ffc38923dd27e66c486c88cf34c1c92181e30651187e32790a6899319e4264815b0c3d27d622f854c895312a427e49f3832e142c25383f70a0127c60ec939693cf031c8aa49d1a5ca41824b1c3cd0ccd24be2f2892e92b700d4773491d817202ec34a473f8e0e1cfc60f88d68b87170c14648f986c20eac4a848eda84e0ad2333c28d0cce0a22460c50523d5083631f820c910f17944e8480b875a181ca1c47859cc62be23c1cc0f07ad1e0637686e91d711dd61f78f428ed70f341e5828a8e8f4be427e471f86e22b4238cc3d3079a10d236ac95b0daa2bf428e8aee8d57114c82f46978c761b3a33cd45128a632ba2e1c5c3050510ce289843286330c6474280cd18d5197e32f85b10b6635aa32fcd470b5e3542006c00d0c6917f62ea8573001a16446de45d591f618d22e5c0330062002a2dcc50512c516de3828f311ff111b686f924e82cb142c5fd413982ca04e4507430385c61d5209cc13909ba11b4602830288db0c0c0b280470e3e22fc44a887d141615ec855908306da08b43c089d68607059450489d7008e059438f88c710ea22fc42d884908da04e40ab85b71402280c33c8303140d16de08a8a0320062812273c50b032e4dd2257c6471b8505960b28126873341f487a81150d550c0e24d907d21ea48cc1ed84e7007e03ec0e68ccb023509566c493f50191060e6ab84af0059059609c84dd030630140b2418382ca060c2368701008e1c6c45f884917ea0db41818dc5147e286412a8a46860728bc50b8255146d060e0b2860b0e2e060a12ac4690b7105962db846d008e04e40ab816513c61c0438d88bf112a15ec6d28d9d1f3e0104380871b117e212445e89db11da17544ee416588da1c04023871b117e21240b2825514d6296c5208a310b723714231846906da24dc50f425582ca11b45208a3114b61c04023871b117e212480181150932231c43a885b0c8e19e47da85ca82cb11b438080470e3622fc44a8849117a04e40ab857b1b4a36747cf836d008208b4181825502ca1e041cc85b908d2285c47c85d589320dbc80187750ef109562368701008e1c6c45f813902ae0c0c6ce822d1b4a01041b688951f3e15ec45e8d91109223143c083990da2095424c81ff06de400c3bc88f90ee9095612a8a3a8b73247482045b789ba04e22d2c53723c9167e01582f91b46191c794446d89b204e21a5c51d08d90cd61b8892883db0cd40f6834a82cb1c6445f8895146e07fc0b28a248b1b36ec09a44af8326230470b43a18dce445a1cfc9371d3a06521ccca2f03fe2872181c30314550a463c1806684ab0be432386190ebe44cc2cf41439e5e2fd209cc127028628140a189d70e2e0c7412a81390dfe011c0a182910e3e22fc44a8a0b02cb36742bd81651b490a4638f88bf141646b45004139828604e450142558c2609520b2c22d06da1e020a1c1651b1622fc38081390e2e050c1488a470732292c4ee8303148213843b0830d8a222fea181c895008e36742bd8da5235a08b41b6878114310a460b281391455091679a86ce82cb04e40238717063a091424c814302ca0a443a38607174a13844cf81710732362c45f80471332268c8d6876105db50f44c742919b1623144438047133e0a44309816319ca266c380857f0ca22fa418685b88523011c4cf8d8b118a1dfc4cd8e8908c6362c45f889521360f644cc8987032a46b44c741658286091438b831d0272011c09f81650e8e181c67284e10a2207c20b2c13f008e05940b18ce482cb362c45f80470c260f2c1e8829102ca279453391ad126e2882148c04713d229ac8d689371449091638b831d0272011c12287470c0e138428881f119ca04fc4c842458272011c0a18991146e28cc0b2c13f1b16231c3e188c50efe221c380857f13e60e84714865100ae3a242dc82ed00ba091482c829103da1fdc60e81650f1600cca4941f182a640449c3939a82c7054480893850ba9050e2958139268904f6306923682733e0409381390286275a09cc1431416050c09e8a8d008e1c6445f889510fa420c2bd90ab045a0db43c08a0d008e04f45468719117e21f4855857b028604f454680470e3223143bf88bf112a04e450086190b4a28420a1cf81024e13440a18515027a2a340238719117e21f438b880b063a058c1b690ab095d058e2c680470e32231c43a87c3117a214c6c888c50efe221c45f889510fa16dc4f983a1095e15fc28a908321563e7c11680410f02058c4cb898f0da216940f889a282c704fc0b18ce5022a0f041e883d509822f8466f83a917ba125c1cf949317d21e1c18183010ed516de4cd8a5d249e)) (q (ReplayFast.packedGroup 6 0x239e27c937090030d4420487e3253e02222dbc4511e2d044e37586ed022512ae0bd806284a7239c7f6401d84c609a412e801d0956094c40085b6924329842f28a5a8b6f24846c38d3d14ce29cc506833714663bb47818c1d024e16dc5214d3d9242361c70283371b8e43f4112868d1ac2096446582bd1a7a356c9c18c089b8f361c1218c1311ae08944048b0f05fe371a702ca0b0bca2842400c01d04ba09ac6c38225161e1bb41838f7a84a700742558f3b04ba09ac26b8a75150619ec53f880109a2289c53184691cce2922112c253044a17624f2c999133617944cf492194ee2a042f28a6e91cf0f1409e44ab84c60974323840e803b0074131825d0c96103a113d0850605007679d82270cf61bcc18d870f0eba0c0c00e8027044a381447384db09ae12ac098927d13c5239e013801d09b6135c255813111ce179493e89e891cf49f44f2467b9b7629b2113c75f04c64534743892111960894135875f04d219ec379870f06c60b8426b822707ae0cfc79a467b924209ac13188e70ebe3cec4f5867b1ebe191c3634f5f9492289c531812714ea15fc3278edf1d3e4b4452b4e9f893a3a7a490cd871242361c3af93db06053a1e26d8e869e77098c12e90fd027137de00e93c2802b11242da8df721a20054003940b074936de0408f3a8d7336dc35c46618cc20f827a1c69b08e13cfe27185429e63011c6cb4f2f9f9e15ac8e845f78e2217da657c65d195d3ca6023917a9e2b111c76d4f119e223f7c30585870b0a47a41eb4f11a39616147ef4f0b81ba07da77ec05f0106110472445358e5a14d26ecc5e506f12bae39a91b28d2f1a5c9704785859604e2358c6b11bb102fe3c280bf15d538c67b583d688ff11fc7184ef783020c72778c1d911d536e66dc91ba9ddf3f4c3768232925f194449744b58a4a126425a4d8d8dea02442c28dd5053e45e43ba8eb11d320b947e9944719be3634969455d85621572773c0e71f5a10a424a875f21d136b62058dad0cc903460688b0a9db7035c16093b2957b10e42028abc9c13037c70440138f662084262844700263e1268ac03700da500c06a8d148f0b02fc3c24419882e106276bc1d903b6427234ad2e5123a464434a436386c63e4a75fd0c323d1323e64783289993430c1fc4bf1992a2fc40ad8cc89a4b057c6924ebb9a8e111c6a645f78bee1ca275cc4570a913aae6ae82ba9bd3147c6f4907c9d433fa46f3907c92a3114c4a84e938de63a4a74fc51d21693a761f589369d271d74a1e4e8d8b0a0032744c65d024d399e2928e638aa63fec8dd4e4f8a3644ac58045fda61217f2718c63b0b521b12717d0691cc91dce24d877293ef24dc0ca836d07b2469216dc9f705b647022c8c591032623ec6d180990b9937fe23a89009baf430c1ff42458c32091254ec129153930669838c190e8d230e461859c9b7729fc2f28a749b7338bc2ce4da1855a0a22569cac506e22b4a3a3c5070e8d36762cf802c8e8f12843a34d99a746265c4b9898e9acb1a048154d61a35e049a6afc5d50c72116407944318d7e10c2637c45f0d912b1e14e890289e70a6c9ed438d813a0e342794391813208ec03a839102520152499c2f91cbd019e033848300ce321409c82f921320654317919c8e331d7c77846259d1639f21f5c09f0a2e402c6b281b88533145c04d914480cf019c2688c850272019c14c84dd0c490a660fd856f032a0fac66d8cf305324262312c09f0a2e402c0dc8103158e13ca2c7c3d517490fbe0c9832c80cf1c5c64281390c7e1c642f192cd00ce3d841c487691b7224da033c139190a019c04f85171b32321409c809f0b99019e64281390e324b342c583ef18de019a23bc76928790fbe04f82351cbe08cc17883ee80cf01ec04f893300ce18942c7829d07de065496f84771c620dfc1c68d6087df027c1f583ef1d4e33cc6af8d61a5d600b2601c3ef00591c666018c850e2e0c7409c863f0a2e36747b083890ed24b7c49b83ef1b42358438c8db987764fb26d0c23504763c2c6d14d9d8e2e300c2704d9984762bd4972829f1cbe1dd46ed8eb08e33027c31f851712660a746b087190ccd36567338c169807321403d8d61013e055c2018c0318df06040be900a9807300c7a38c6e9207142c8958902890b12146ff48f9875a23e26b5c53f0d1242ba6b2c103158d35861e583d1126d357e09292969a6704049394cdd99ba355a693c329060e49ca688c29f183e332c3ba83071b45342e31f829f0b9a027404b87751d323ac4a2384cb0d0a0fac31b4c1f853e43f42e68775013a3a6475889e7183d337e14f85d8946b19bc51a4cdd85423ac2048c3f104662454375809099970a7c9a986830bb132be8028d3310f53216167813898771d7c61d46fb8df62a444f14c3f8a5a515a0ffc6ff03fd30ee31d906c896f0dc425b46fb93b204e432090fd053e133417489db06e242cc4f293f727f60b2c4f6864f13d21bec82e4c2d89c615aa483c6851f51163e03d93ea8953142c25442158b1e08523bac5910ee9140e3868502845703747464215860a08aa048c091042a241a611c7051845177e0e085de983f039475f4bcba576049a549c1bf0a89133614f84cd17962a4c00d801f028a307c37691c51fa5307e11986a707f12a263808a888a974c342a54c1d94420dc45194c1b8ec21d4c7b890a891db006c4764c1983ca) (q (ReplayFast.packedGroup 6 0x315c6a080ad1a8e03441e0811181da352c0658d4f182e1a8481740d1800602b46a380b7017202ec0768d4b1a9a15446898d5d12be315a056c0b7017202ec0768d4b1a9a15446898d5d18ae03a45fb803101de35040568d49022211a40688d5104570b149c04111816e02e405d80ed1a9615446898d5d18ae03a45fb808b9b2a022a056c0ed1a96154468980b7017202ec6ae8c5701d22fdc21e8357080e33d43cb87931c8e205c9a8851d07bd000e6a680ad1a8e000c62b822b1a2603a40888faf1a9104460748bf7006204440768d4b087a433c068c0ef1a8203a45fb807d00be03b46a5843d019602ec05b8403081617046a28d3f06b60afc1fd861d01a21fdc71587f90f1639b48628f3d039a334c0ab930519fd034615f805f052a40541078d391d923ec406881cd03a233fc0848cd2845701f402f80ed1a9610f406581c7077208ac0088e49107a0b542378bf7081603ac6a28d410d420f3c6a743b9822203b46a5843d0b7e2fdc0758d4105860afc6a18d3f077220fc41787950cb635241ab84070fc63ef232dc0ed1a96032c04685c18806102c728835b1a890ee60768d4b01962dec23784731daa100c20386991a9e0ee46a445bf819600c416a8797010d0b5603481eb016e196a088c05f01da352c21e80cb1aa204446a080ef01d6344c5fb82d51a920d5c203846f14be210441f85bf105e198216acd51022235040758bf701de344c02f80ed1a9602dc16a85c111a6210432dc78b1ef517060888d4101de344c0e380eb17ee03b46a5843d019602ec32c865b1b5a35142df884110ca11bc298840309c61f3a2dfc0b71c8e1e2c62a8f3d19a6055c78142d59a2601f40768d4b016e00443c38f80822301f402f80ed1a9610f406582c50d3e0b541158841107a344c3c588771c9603a40e88cff17ee334c79e8157260d000e0568d471a9a000c6a480e117ee03b46a58d4d0b7e04446a245bf887a00dc96241119a92020c0718d1301ca350402f80ed1a96044469f82bf04560ede35083cb1a9d04466a480e31a2603946a080e101da352c0888fb4843b2fdca4c8d388223017c0768d4b087a032c3c387910222211417584728007038c68981c701ca350402f80ed1a9610f406580030f0e1e443c58821108a2c2c10e846f05aa34fc1a684031ca23542001c0e31a26071c0728d4100be03b46a5843d01962dec001846f08e63b5416a84030d32353c6a883b91a7e2c2c1db8e4704390ee672890d90b7e430a1dbc34f0796351210ec0ed1a9603946a082d51aa210f4065846f080611cc34c80e31a26071c0708bf7017602dc1d188a3098a16b466990d9123a34fc39c8c3310ce14c427183f900520552001c0e31a2603845fb805f01da352c21e80cb108220f4723800301ca35040708bf701da352c05d8b7b05860b1415f8d431aa234fc317821d07f60d3486188a30e9a16b43d4421d81c22fdc076821d1a9502b60768d4b1a9a10f41db83b91a920d840568c5701c203945fb8d41058a0afc2e08d511a7e2104728878b043b107c7d940ad9a9a0edc1dc8d4901da352c21e80ad0f2e1e743c588450b82350407780eb1a262fdc79e8e0502be327a056cd4d076e0ee46a48361015a2fdc07580e91a82344c16282bf1aa234fc728862f08062ae401d8ccf0a1234e464f93d3043a3a0a056c3b91a9202b40768d4b087a032c7dd8d4101de344c79d8c9f02be39367268f3c9f7717044208fb18f16305a79dc0ed1a9610f40658e050f22211479d4e0580d202dc7dd8f3c877303b46a5843d016e3ec4420883f0f1620bc3ca83b91a82039407780eb18ae344c5fb8407199e381479e4fbb82ae3c0446743b981da352c16182bf1a8634fc7dd8c571f9a351460b83b917ed3f3688384e51f7b0c8c67f4fbb9a7e03b46a580e11f6b2fdca4c82a91a713ece1698d449f6303b46a580cb08de101c2028c571a8a03947d88d40876f03b46a58d4d087a01e462b80e101ca038c5fb8d411f663b542e08d4f1a920edc55e8d449f672fdc02c8d1301da352c21e80cb107a000e0018e4b02ae233c7d6d30719fd000e02c8841107a1e2c008800300d917060768d4b05aa3b546a88d4f0b824e5203cc0ed1a96353421e80cb00fa01e4669805b03a221dc7d6407981da352c6a6843d019602ec05c80791a2603a4a5e8bf71a8200c403790cf0f22102c4228d451f633b541db8d4e9f5f2fdc01880ed1a9610f49ff407980fa03b46a58d4d087a3ebc03c80109f5f03b46a580cb1f5b20f479dc46f12bf102c1da8d4480f3016403c8bf682eb05d466945bb8c5e0c7c9f885bb219503b607380ed18ae2fdc79d895f1e793eae0e381c51a9a32246a14f9d868e350a79dc0ed17ee03c468980b71e753e3e0ab88cf02be3e5464f4f8197ee344c7bdcf3d1e77055c79d495f8f121e540768bf701ce257c62b4e0582ae38144674f7199fe40446694f6b999e327a7afcd1317ee3cee4678f0382be38167808c9e96832d0439b42db8af6027c84f846305b52a460cb829f1c0901d611e8a9080ab01d402a4e879dae082a733c23512052b1e32082bb1e06026456344159f56399c20a8bf49ccf0e2c96f4e1da6123d62702ce772259371e1ec82330b223bba6b0c297056d0e7e3268e9b05320e7a6adce9b032934f606a8e1c9907278c03389ea983b1a341718d87001929ce2928c83186d) (ReplayFast.packedGroup 6 0x34fa076c07f1b5638846a080e5854a34fa070c7c91de502d61a7943b074502b63c88c16812b01a40f5815f193e233c046c157270d01e616182a51a81000e05b80b500f2315c07080ad00f2315c0708bf701ca350404a8d4d016a344c0768d4b019602340018d3e811b01640e3843d16161e2c73f400380f2315c0728d41016a344c001831f1f3901e604a8d4d016a344c0768d4b0aa210f4065807908de20fc3ca808c80f303b46a5840b1a8a01e40768d4b0176100c20387cf1a9102d605a8797016e02e405d8d5d18ae03a45fb803100f203b46a580cb1c6a33d40448d451a92100c3e740b5816a327c05b80b90176357462b80e917ee000c3c58f3d02b6053c66940b580f202546a687a319fe073400180b7017202ec6ae8c5700fa03a45fb803101de35040768d4b012a353421e831905860afc6a1831f1a7d01e62718078815b055c7af407981da352c04a8d4d0006032c05a8c5700fa01e468980e901de2fdc6a08059006202b40a78cd3041a4eec67f8189010e350c7838792841b3ec43e541898642000a0a7c10b050102b604a8d4d039a07447b84079816a315c0768d4b012a353421e8003019607ac2a881c700f2350c65f8cd3021e35140a7852f10ca21ac3db87db1eea07dc64f80ad119d053e04a8d4d098a0622087c40b254a38d203cc0951a9a071c0768d4b0aa207ac05a8c570006032c05b807903ee055c1a38d4101d6233c07ac10b029d01e604a8d4d038e03b46a5855100fa10f406587d30fb6218c422853111a611bc39c873b0d32101c6a893211a9218bc68c807910ee017c6a340b5800603940718d411a2602d465f8f9c816b03b46a580951a9a038c689855101c2032c66988cf10521f5c3c58140812b000c0768d4b01960edc68983df01ea351405a8bf7079e34543c387890f1a1f1c3ca87d9012a33fc71a81f718ae153c0728aa11a82138c1a3818b1a8603f4114409581ea351407683b7016a0f3c5fb8d150f0e205c04a80031a9602dc087819f211e0832255c4e3220d02d607a8d4501da352c0708c57081603ac6a08003076e344c1ef8e350f261e743e38845227635442558cbf0642171466980b519fd12ae0758d41076e3e74689409581ea35141db8d1301da352c255809489eb0f0c6a34095812a33fc07a8d4500060edc68983df01da352c0658bf7079e34547a487870f1a315c3e387d901ca07dc6a0854f068e2a846a184e3197e03460c580fd19a5025607a8d4500060edc68983df0dda1ba437780ed1a96032c5bd84f517ee0f3c02c8d151e921e2c62b80e501a202546a08e3d218234fc6a48439161513d607a8d45076e344c0768d4b095703ac0708d4118ae102c71a879d108a44ec6a886b91f3903d607a842d879a2fda1efc1c50386350c114ccbf19a505564128cfe81eb0edc689815519a6070c03483cf00b2000c0768d4b01960ed46a3843b01ea03946a08e7f0f162c2c69f822907be020c03f8d4919fe043c00743df800601a41db8d13076a351c07a80e51a8201640aa8cd3038603b46a5843b01960f3c73f878b161634fc1ef831f1a850f7e03483b71a260ed46a380f501ca35040768d4b08760f3c02c85330f0e05020aac003016e042c0aa43cf876e000c37686e9016e2dec0ab8649119d0ede00186ed0dd202ec05b8b7b01d22fdc1db8d45079e055c3248cd302b641842b18c9f097e13841e58dc8879f02ec05c80b71aba315c07483b991762fda1dbc0b7017202ec6ae8c5701d22fdc0768d4b05ab102c045420d89c6441c6a44189876a351a0a0ce7f17ed02b608284aa800703b46a580cb015a351c0a08c57000603ac6a081891a8a102c01e83d51a9e1a84452883f0f2a08320c4c3cd0007050462b8bf70116000c0a08c5701da352c2058d45017602e40568d4701ea344c713876a81eb315c5fb803101da352c21d80cb03d60b5407a87970f961f5c4208f491a8a062423780cf0806101c14accff277235220c4c0ed1a96153c55084e3041a101c6a484f919fe07040c4420d819602220a0c00301c2038c5fb8d1301ea39fc0768d4b000602b46a380e101c6344c07a80d11a8a03946a0843b019602ec3c38791105a21140a084730a9e0f2c6a783471a86091c39c87511aa2197c3344141800602b407080e301ea03446a280e51a8203b41db8d4a81a3038c68980e51a8203845fb80ed1a96351c21d805f019602ec05c803701a2360403685ad0f0e1e443c58817108a050434c869f1aa23c7c3488d430c3a0714a518c311a7e18bc6a4414181da352c0718d1301ca350421d805f01962dec7a884731a92153c1af8cff00fe070429980a91616350c6a885bb1a7d03d66898f8f17ed02b61e080ad18ae034607080e5051502b65bd80bb00060f046a783b51a8a03b46a580cb081602b46a080ef01d6344c5fb80f502223544068939524ea35243a58f510d3215ca088c43f1e8503466a280ed1a96102c0428d4f0006032c05b8b7b1ec603446a4842d087211bc2a78f391542372433f84e309ee011c67f8ab3217a2a1c2ef814119a503d66898841107e1e2c3ca8e051ed5034627a8c3d27e2083455040ad80060ed46a280ed1a96102c0428b7b01760f046a782e90d420f0c5fb80f50222158c6d9916f087e35246a8939509ea3d8a001c0ed1a9602ec05b80b91a9a10f400185511a2603a46ae80ef17ee)))) (q (q (ReplayFast.packedGroup 6 0x8a610289c9139508162f3888682d300945bd80d9006e500c3c487911036211424f837706fa351c1a68351078235246a793950222166c6a88d391eca173c11040d1811a352c068802509b2263a068c4bf1a8a03446a3834f0876017c26c80030816315c3cf87991a26069c67f807f038205a45fb83d5002e03f49c38cd282d3070406e802528061e1c3c687c70fb207dc2a88d4d1f2a40c466940d189ae136425f8d45095a009400183c307822fdc6a780d9006e500c3c387890f221f1c40d884502d2102c2028c571a921e7c3cc856b1a26069c09184e319fe2fe473881c101a105a601289ab06fa044402385e70bd635444d3866d135102d66a383bf17ed023625f8d4502d235241a8808d095a00941e984bb097a13641e884d717ee353c3f38d39016a08a453c8204845335240128b7b008e26ac4e7840907b6315c4df8a7b0a7e3b9a102cd4f1a9224946158ab7051610241568c56816b062405a8a7a82d312fc6a2808d095a00940018b7b089a12541e984bd09b20f441dd84d717ee3c446a78d47069e1f9c69c82051b4e47a48758169153e087625d800316f6306466984c51a9a091c38a8199044108161e98025011a000c22683d11a9e125426b84d907b2081402389c3139e08744ea89b909ae118c2928a73070e193c8a98a74843b1d7c6108474840b0da41fb8189236e2ee20c4c0250a8626c46a640b59e4a4c2a046c403011a02d46894169936e26d44dc40b5895a0f4c25f8bf71a8a035401b8025077601b46a387891036127a046c403095a00941c48d451c36334c1e983d107762fdc6a78d47006e127c40c881f1042004c3c8944f1a9a01cc6a88ea91a8100960c48c5702d22fdc0128d4b011a344c0ab80030ade08741028da903ae353466983bb078a351c75d8d45098a02d210ec08d1a2600946a5856f0312315c0b48bf7006203345bd821d035e0f146a28bdb07a20eec60b8d4f0516351c3c38789069e20843ca90130112354420186aa843b0234689816917ee327c0ad8cd3004a23346a54189804a352c0468d13031206b464f816917ee056c4668cd2831300946a5808d1a26055c00187a502d22fdc02c80251a9629a46a2808d1a26055c0df81d503b607640eb8cff1a9a350c669807f02b6327c2b2879f1a82100c20d80d7058635241a884430f421f8a0b4c189004b05a40468d1302ae000c10e820302d200941148f7309b630146414229811a344c0eb8cd302d2055c5fb815b193e1344097421d82d202346898157040d05a6012808d1a26055c00181ad193e08a45fb815b19a6075c1058025011a344c1148bf701b2068c67f81b102d2351c21d805f16f6158c2b88d4d0e6e073415882af043a3504155878b161634fa114c025011a344c0d881691a8e10ec5bd822919a60f341ea8d451a9e0f3c2a785630ae2353439b84c5185e391c4208ed5055e35021e7c15702d2351c012808d1a2606b41148cd3079a35140d18cff03622b746a684c5185e0afe9938822845302346898025035a327c0d18cff01f601fc0d881691a8e10ec02f8b7b18220f341ea85630ae235146a68737069e073400b82af1a82037c15f4169878600940468d130452327c0b48025011a344c1148c9f035a2fdc1da8d45006e036402c81570006334c6d483c11a9a353c21e81d1040607540ec8cff1a8601fc1e78d4105864ad21e7c2a5076f3464a6d422982ae02346898bf702b62f3c66940959bb60a2a012c0951a8a0f2c62b808d1a2600940ea8cff079e0edc66980fd03b2350c114814f00b6034c71091b71a7d0f3e04a82a7879a3512012c0951a8a08a41db8cd318ae0234689815700062dec1e68bf702b6327c02882a711d61ed42b18cff1a9a03f40128d4906b63a5a153c2d70682080c47587b500c6510c08282a706590ede0468d1302ae2f3a1b9c2d908b23b6218cc10100c50b560698e61011108a604a876b1a89025662b809505aa2fda056c81f015908361408cd2812b0f546a7809518ae09c469c840b041a2074882834f09e90836205803d01a61e5c044414f887e10f46a88ea91a9902566a78c5708160db40698d410d42053c67f820d012a11c2106c463011a344c0ab843f087610e421e8d511a8e35246a6836111ce4a6c45c862b0869053e350840b01a602346898003012a093489d84711a92354421b843d01e635346a1844f05be1e6c69f4095881600f4069883f0f2a0222046c157012a2fdc0468cd302b2327c1e183cd008a0f4c6a38d451a960d3c21d83d501ba353c1148cff01fa053c62b840b021e38d410685df063215443ce8def1a822114126414f811a334c0ab8159193e02545fb8045079a35141e98d4b0786351c1a780dd045233fc07e807f07aa10ec0e1805b002e053c18cc08d19a6055c0ac8c9f012a2fdc02283cd1a8a0f4c6a583c31a8e0d3c06e822919fe03f41ea8d4f038609c469c91051032061e3e38186802f353c0a78271054a005c69c8d3f06e20dcc10987dc829f053c6a7401784e20a9469c8d3f0082166c1098016857f353c6a086a108e220fc3e481868453040c0958131034e12b462b820d8816215a046c157260e02320c4c3d31a95023604a8bf702ae02349d680ed8786351c02f83d31a9610ec06e83d51a9e0f346a28cff193e03ec0e08d4d0aa2043c62b80ed270a350a0a7cd41050a1a8470482bf0552) (ReplayFast.packedGroup 6 0x1e1c3c688210fb2113400183c51a8a092424a83d11a9e513c6a886bb043a35047198347019d0926012854f0abe07dc0e38d4c847f01447068c9e84530f4c5fb80d500a2327c0198cff004a01b43c58051193e1f2c779421d85b20b947ce8d40836713140ba930719a505d62628174828300940f281db19a620a4689412da8063a2c55e411988b64e5494d84f9078230ac2a640cf83be350a028c04f09a20144035c4dd025d0146027854f004a033c62b81ad034e344c67f807f038201ac6a281191a9603740fb87d70f16500c5fb83c300a2351c1ea8cd300be0d3c21d80fd043904660358d45019e315c0d68d13034e33fc0e0804f0a9e00941e98bf7006e0354662406b819e315c0d68d13034e33fc0e0804f02320ecc03583c917ed01ae2a7802501aa07dc3eb87d90f1604b40358d38825b2dec15682a90aba350469f8ebb186504660678c57035a344c0d38cff0382013c2a780251a960374087c1f70fae1e2c1e68140819f013c2a7810f1a8a04b45fb81b31a2608a46a580cd004a3cf4067878d1a9a1f6408c4229821e0f146a241b3825a068467f81b31c36334a0d9c16b17ee00943c38f3c82d71f1c818412d854e043e08780d3019a05ec6a5410f809e153c0b58cd3025a0f4c1e18d4b1a8e10ec087412d8a9e00945fb8f491a9615bc689812d105105ae027854f004a04040b68e711a9a01445fb8f491a9615bc68981c71c9904b63eb808d8f163cf2028c4d100a1013e012804f025a35140b5808d0806106c62b803d01b7036c0bdc3d317ed036e79e80cd1e890236027816b089a000c24a808d18ae02d601283d30771023634c808d009e05ac226812d1a8a2dec21381ad034e10a468986bd0e6e1afc67f81c11a9e1adc6a0807f1aa2036c16284450bc202d2046c16b009e000c046841b0f310236046817b17ee01ec097417b809e05ec62b802502d611340018619092a100c7a3417b98ae01a4027816b089a000c145817b05f212520bdc0251e7a1e243ca80cd025a351401e8403011105ae0968d45011a05ac0288bf7006e3524012817b18ae3cf406684091e8905ee0b5810102da0234937416b809e0f446698d49025a3514027802507a60eec5fb8d470882378402783bb1a8e11041e98bf7010604b46a2808d098a353422881311a2605e49718dc909c104c6228805b004a000c06a81c31c6e1e1c3e38877057a03240f0903119fd04b61e2804e819f037401280311e7a1e243c687950fb2022481d80cf08060a52054c0dd004a1892028c101008a05ac098404f9a960094028817902f605b46898bf719a602a46a383b5078235146a794030f0e205c0968d4d020a013c67f412d804a500c3c687d901ba1544414410588b60d7c0f08d4909561512027c02528061e2440d87870f6600dc6a381c300b203740018b7b00fe03f43358e910e1a041400888771a9a10fc21c8d511a9232f47b283611a860c2c096876f041e00b402781251a7206cc882412d86a60d547684105804a500c3c387b31d221e343ec81c300060af41998d431e1615446a6845b1e2d02a602881791a2605b466981c302f62fdc02c8d4b01ba009421d8833098a353408283cb025a33fc03f81891c9202a46a082291176315a054c00301520b0c6a88cbd1a8508a6028817b020a0f2c6d0418997ee0094751412d9a9e2fdc02c802506be07846a48ea30876000c4208efd057a032422f8d51022236dc16284071a7e35041528c56820b01440b68cd302f2344c6a5817b17ee20cc2628d4d08760e7406e8025000635141eb803728060d3c6c085e30f0e1e243c587b31e92315c0828cff034e09b41af8eeb0f31041641984c3098e070c02c80dd00fe03f4748876f0602160445a8885100e39e418a40519a96023401280511a2604b45fb83c307aa351c0979399020a041c0808cd3031235342708dc90492150a10ec0dd004a20a408787db18ae211400b846e831303742a880130fa620a2096c189025906ce001840308161e6462b4189804a08746a294030f2221143c687d90f0e1f1c3d980691a26037404681151e92315c0d381b319fe01fc0e081f70aa235347ca84e119a63fbc33593bb031226bc7a891d4843b344c096821d0632334a10ec3b51a8e0f345fb83cb01ba02340128833098a13846a68dc9204e150c27181c30f9a4eec0cb8cfe825b023409740519a9602340128003043a351402883cd076a2fdc6a382291b5204b46d88d4d01ee334c262823f1f0908a66a58bf701b2351c01281ad0342315c67f80311e7a1e1c3c487c70f2a022481d84031a92018c18c80f719a60724009818b276e353210ec08d043a2fdc1e183d51a8e353c1a7843b025e06b462b803d081638d416a82b10f2e199440e8dd8843b081c01281ad1e92315a0c4c0dd004a2dec5fb805928061e1c3c687d903ee119c43b82eb1a820ab414482af0e4505a61ab8efd275e1db41f082bd0cb2138c30e8d5122324f22068c9a51356179c4d3408d811a352c256802516f612fc25d84bd1a8a136426b80d1080605a45fb83c307aa351c6a78bf50562199432f822903121abc1424189895a02346a584bb097e3514068840302d22fdc1e183d51a9e351c26c82b10cca197c01284d717ea08a477184590c8a16b461792770ebe0624708821c85630d3c4118e47103621048828d3904e2350406f86a11149)) (q (ReplayFast.packedGroup 6 0x3742218025080a04b42378bf7108202547238064814b017c01c8d4b0aa203740e38025021d017e01c81c7002e35240288c9f004a0f146a2803f00be0f4c1dd8bf71a8e0354036878b1df9017e02f817a812b00e428d8051036613140ba80b480bf02940288c9f078a351401f80171a9200e4221802500da1e1c1dd8d471b02004c66983d100be02546a78d41021a197a04ac0171a9207749b6815480bf000c16182c51a863bd46a840399a9a017c01c8051193e017c6a2803f002e352404a8d4706ae1104012854f0abe136c26e8d4b01ba1014096846f17ee21041ea8e47103a353c33283790b5a165c102848701a1017e00b8d49012a351c1ab844100be014464f802500060f141e683cb1a962fdc6a780dd006601b40c487870f9620841d2865f197a350c0e294a31a7e3b4c0f0823e8073005c6a480951a8e110402f8083004a000c6a2803908a20f4c1e88bf71a9e03546c08e370cbe1e1c7d58877057a03240f2813119a500e66a280171a9202546a38357088200946a580dd080a00e41ea8bf7280636043c387910f1616b44108817108a441c1f088a509c61a6432885431aa21d2c3a2845f152605a201ccd45002e35246a5840501ba351c6a7803919fe078405488a5108220fc723882f0cca441c32f84e324c902a600186a10d3635047898d508073005c6a48d4b080a03740288c9f0882017c012800301f600e462b80a9049a04446a08d51197a350c71080e4815303ec01f88410f5e046a04ac0171a92014464f8025076a35141dd8d4b07862fdc09694030a9e1e1c3e38817020a08fa03ccf270a85005e03c8c5700720eec03c8c57002e344c0288c9f007204746a2803f004a033c20180da80f3025420d8d4b002e344c0598d4d0aa210f403c8d4701ba100c23783c301522fda059c0791a8e005c68980950836352c06e8051193e02cc1e183c1272a33fc5fb882509c62ae4070854f1856150a059c1e1023101e600b8d13012a106c6a580dd00a2327c02f843b03ee33fc03f81c100f202cc3e68ef280f305040768003057a03240f38d4300f234620fbc141012a108c2108b7b0e6e15841af4141812a106c6a5801703ee344a076c0950836352c00b8d1301ba00940764095802e344c01280951a9603740a080ed88ae03b20a0c20d002e344c0288c9f0282351c2b590c109c60f0c67f882517ed0506106801700a22dec0a08bf71ee609242b0855b036e237427c9258849305045fb8f73012a352c21d805f041a005c68980dd00a2327c1af8cff036e03ec285854503ce350c7108d3f054a0d1c6a04141812a352c08e8d45041a005c6898051193e0094a0187870f8e05042a7835f047f3bcc67f4141804a02546a5811d1a8a500c3c687d90876017c10680171a260374001814101920af411f8cff09f2239c2a683fd06d2241a11fc07f038234f2106c0171a2602546a581f781ba0094076cd4d038e15440fb811d1a8a00943eb878b28062fdc27a87d3004a04746a287d70f16500c5fb8e471a9a005c6898051185e06cc0ba8013016b03b46694095802e344c1dd80ce802f014464f811d1a8a00fc0018b7b016a315c00b844d083615bc1dd84951a8e0f4c1e88d4f012a030c11f8d51041a513a11fc41b089a1adc35685a926d247fc1fd420d97ee0094a054095802e11341dd8d47023a35140288c9f004a000c2278eaf1db2353475d8cff19a6131407d82491f09005e08e8d45004a000c6a5801717ee016406c94030f0e1f1c021820d1a8e11541b080950192113c76781bf03b2353467f8d43087a392c1688d191aa218bc712414f89c6100204ac0251a96005c1068d4708aa0f0411f8cd3023a35145fb94030f16030c6a58bf701b2016400180951a86073c145814f1c7e528c69f420d841a334c11fc173179d083621d8043004a04746a2801717ee500c3c387b30f16036402c80031f0a35342b1835f089e33fc15e807f03923922021c051193e03dc07c820c802f04746a2800307860f546a38d4f069e10ec00b82b1047e0e9432f845901e6010c6a187b3050a350435082c326c90a16012800306e63aa46698f851a99010e1a78051193e00fc40c883d220a0de469c85e504e2229406f8d40802f05fc05a8c5700860f0c6a3843b023a35141a7805f07aa014464f84030f4e33fc03f80fb002e07340e48d4d275a334a05ac0b5007109b67c284c504931ef44158f2c823b047462b83c5007104260848280823b0d6c0288c9f004a107c02683cd17ee00cc1e28d4b01b201b43c487ad04920e6c25684d9023a03e407d8fad19a509261e59085001e09b412483cb078a352c1e683b51a8e2fdc06c8189113e10ec6a7804d0006107c050845708b235348958d510cbe176c6f5869b074e1874331426d8006107c02680a106b640641fd424987960f146a583cd076a351c5fb80d90312210421d8d4f009a000c20f80a106b62dec2a7851122024f842398ed517f61a6c6a087611aa20a941c784591ce508a674c832c81c3116c1b084010ad6014464f80031e9e08a40a081e103b61f5467f80e11a2508a62c580c90a8a15346b28e13115505560288c9f03ae07740aa8d12807308a41e68d4b1a8a38d43cb87af004a3d245fb8051193e00e408d823f80a2327c07c80fb19a6435c67f422997ee009445d421d8ec6180484640cf82f608a46a380d5047e) (q (ReplayFast.packedGroup 6 0x126438288e311be0dbc1ba8371131e191448c91df0c9e212461b8a73257a400c46b88db01fe215443a93410aaa10ec06e847110821edc3b888b70afa0d9a052c9930c86477c4248dc506da310409e8a791336029409384630cba29ca068c9931342015c4cc860b01a2266c99a836d15b629e47448e0681a3268402b8999132609e484540cf814626644cf80cf080605ba067c99113261ce49d18997131e3664234886f1cc629cc424899b0ca6474c6e2812713320db42fc8a788147033c4c78993132e261c06880a31ffd033e0688993132e395c46a884923a6033c4c841059842261a067c05709ae268205ac057134202d40bf805713421bcc3b280ce816b015c4d084d7130e265c02b89a10eba1bcc4c8867105d9015e09c80b500ae267a05ac105016a268c47f8bfc820b015c4cf80b51346036c34340b58e2e02d202bc7170272019c4c78057016a268a07dd0a309420514070938a80af26842f5840301f6266c0bd81750dfa37f48598057132e2314116837108d21dfc37d89910b8e193c4c98e6b1b9e37341c88105132903ee4d085eb01f606744c840fb934203ec4ca8507130e2a4409c40fb81f6265c23489a10bd606249a981388313193c33f81270af62b8207dc6f70ec203ec28688dc82ff05ec4cd84d3015105ee2bc8761131e136c4d080fb0dfa179c6cf8641216608b41b886fb1ec226420bad205134103ee09c89a080af4814462877f117e2254093857b008e1bf46cf822d01f605d402b8e2926720ba41478eed131d05d64cf80e5131e1bec1b889bd132102d64d080d100ce263c05a899b0bce42cc6fe8bef06e208b428d89910df6243c0ba40b5853e0b2c9fd899f0c9e02d20bac9a10bce2b245f74173a0fe049a0b7cc05131d05b62628de082d727d475286ca82d3031405b80c303b63b3c85c415582da0c6200dc01b0c8a14240aa87370dc2411c048913d012d0556395801b0a1205ac048913d013e025e09c89ea80370554322850909f20fa400d809702de1cda04bc6e305f24c34194832d1c26025c245816882df0be400d83ed0c8a368c15d938f013a0a6c016401b82aa0fb41f4802700360c1c75b930d1b1245343af8767048d05560aa850923d613ec37084a702d602746ce416b8a1227bc3228d7d0862358423d41698c8a0adc15d8e5b05363b220aac091026905060cb86530fde4b0c14783d902632434196412d8ca6145c32682da823b4e1454a41198ef2166425841118a4a322a087c68126a5040e03a810282131614119823904821f841fb802c820b146c4814103820628dc5358a471b1e22fc42491d300ce2892081c9e9148e13445308d8f118e21d426c8529133d03ee09380471b4903b632788ee81cb036c4cf40e18092040c0d3812a81b70be43af914c81a30cdc4c640b593424a244c640a981521d7426b80b31332136c379867f0cea1a244cf80b5019f50f44c340b5824e265c4c98991131e11a48e98843109226544c3886f247a4b42059c5831a3502a62178999072a146c4c8875d0de6136c4c98997130e50f4257898f133e474c6f38972814b3fb413886431fbe49dc1b28e308147145c0f583eb013e193496f8e9d090a303457a81b9089a0ae40c78e3e812b126c1cc408da84619ea032c099056d017e28786d680a33cd46c48fec809b142c5484043a60e4eb493184fc8073336c012c53711e60b9488b401781720b64a0d400380a2327c0268bf70066010c01c8d13002e3524041802500060eec1e083b51a96353c6a280d9280604b4202835121ce1e1c3c8859b102e211469c9107049a04442718d411aa20a8c55f845d01e635346a18521076d01361e180438072344c02681d7002e35240288c9f004a017c5fb803302e6010c0848cff00ca158c2b78d4d1a96073427280d926c1019601c8d130006082a02fc0391a2601340eb816f02a501366a380391a26000c669805f009a13146a681db02fe38e2026c04d19a6005c6a48d4700ca4d42036c45f0ea24bda032c051193e03e400b8d4906ae110401280031046209c4178dc107c23e1433594051a9a33fc6a18cbd0646424a02fccd31a8e005c6a48051193e00945fb803300be01949a8405f81462fdc0268cd31a8e13146a680391a26158c0ed8051193e00cc00b8d491a8e0d5c220802500be352c06c806d0f0e1e444108817108a4ebc3b683e1012a11c202fcd470072344c00b8d49004a36d402f84e3084a1db462b808d1061028e0288c9f17ee00cc0268cd301f2005c6a48d47088200e468980251a8a09b46a685630146352c6da84e30eda3ccc41840a38072344c0ed80171a921104012940301b21e1c3c88d81102e211461891071ea2025632884e324ca354202fc0391a26158c0ed8d47002e352400184511b6a4c2c24a83d109c6353c3b688311d5a391c32f93ae809b014464f8cd301f2005c6a48d47088200e4689802500062dec201804d1a96017c6a2840918ae0f4c1368d4d03b611442b38cc1092a36cc9858ee720d500fe01f8f2d00cb209c4158dc10f22028c97f405f99a601341e28d4a809b100c00b8d490072344c203840518ae351402687a719fe017c06c842c80bf014464f8025079a2fdc019806d02d61e1a01cc03900be352c2a880171a9200940328d47014a351409683c317ed019603280a51a89019600b8d4906ae00e402f8d4b0aa2) (ReplayFast.packedGroup 6 0x2c0495740e58072296c072806714c5039607f8a650086298400e8a5d13c2105452d812d024e162c665829f26a6307c11986ef0dc61ba418383050eea1a0c76482211289010e00e8a5d0596049c323801d14ba12bc01c8a5b147e010c26b8a2f13c24dcc0728a4d1602287483f8ddf23a5039648c84830cee065449b837f0621010e00e8a5d0f0a298a01cc01d02e2297200ec0e50bc6010c00e8a630bd2011c48f8a60803b03942f180430eba00746948d1b22ca049c2bb86ed06da00e4530865109ae3e345178a3f1b8a21344f08899032618a43114039847a00e200ec5e324fe015c2d68dc9003a1d743878a0914b6248432382f9231a1b3c26b8a1d078a0eec51f811d145e04fc1b88cd50b6633ba021ca0901ca03cc531812b008624843238b0126e62782021c0f314c629942f180430212298444c88d9182504ae0728a0914ca44d446b8855101203cc53183370e16137c02b8a3f1bca04fc36c83130b66133a084c0f314c6178c69490851a36459409386ed00862984905828f1d2a0cb40c989e0808708f402140f38bd2011c2f38a61053e246c52d40e58b5a039453280f314c6364c45e8d9114123edc89a864f0a3604e4320829f1baa4ccc7d48a5b13ce1bac64280671f822a5a079c0e514ca03cc530810918262822084c0e514ca03cc53084d7145e28240848a5b11b21dfc32a85ad0c1e42148b2839307063a5435289e106922fa40c98e9913ce1ec46478d3682130cdc46c877f11aa21f4440859d115e08b41b689e105222872079c0e509be135c02b8a3f0c8e2994517849913c24dcc58092af1411039607280f281ff3a4c4f040f394c61bf40798a2f0e3622fc43e8109143a22bc07f410994c6278420a806714b503ce0798a61137a2782082c4151b1903ce0728a6301e603fe03a8a5a81e7039453186fd121642cc9028dfd117e231446388c9045a21f444a877f0f86205461480f3143a1bec4578a2f0a2a4ce426c8a3f024e015c14f90fd14120c740f882e9027e473c82081ed19b2195c99d829281e71934685892f024d03962d680e514b628fc26f80570c1e42143ae870f14120c0c310813f19ae08f48b28cd1079a0f145f3814919f103962bc875d0de6135c51f8a2f17ca2874a1e89e081bb0db48b240978c8e178c7c18af080d70bcc6b0406382123e9a022c60900871d8c01cc2f904a5009629b8761004a239409c84db13d6010c0128713101a00e463d40438a0a14dc9e980250b4a01ac031809701ba1744095812f008a1bdc250804315d9037604b85370ec2009447287130702010c37086ef09023afa04bc06b0a0a14dc53d84ff032e04ba035c5050a6e4f4c01285a50d161d843f5880d02f21354991806b09fe077c19180c9021a039c0cb9115056501ae0128179264614dc3b088e50e26010c37086ef08323afa021c0250b4a1a2c29b876111ca1fac9c481df08f24afc072402589b613740358025012e4c8c282804305c611f405c8191036d010e04b932307a2025c01285370a0a037402180f303be06dc05c40f383d2064405c40dd80d6025c991810d063a025c1ae932280d714dc3b08759067a14dc3b0875911e61b9c9c4809701ba4c8a012c02509a201aa072d1e908ea135409940258e9e0092068c3d10515009604b9323004a0344359847c81a3025c99180250a6e1d843ab80d101bb077c23e40d18dc2025c99188f308a6009429b850509fe034460d862b2885034629b88ff166616e204bc4db012e034406e80e5012d034647f85370a0a034447940e583b223fc09c8537092627aa06ec09711fe14dc282911701a31b9c09a84fa812f025c0688537222e1b9c9c481d509ba065c10140d1812e14dc84e8201017332144f5409781a2037405c80bb0402038c26d80e511e61b947d4809681cb397c34840dd83b214dc06e80ff01e503760ec833d11e61b9c9c480c909ba0372068c0ef01a207646ed810511e61d3c072410583b214dc07fc459225e039626e820281a303bc29b87610a0a445c3ac86e705b213ec22c80d081bb065c5e640d18a6e3b3c07983a1271102ce52b80b3149101860308a7e819f135c52b80d109ae028c0678a491426036e236927a81a3028c0f980cf89ae134453140b58d0a25a2059c173144d02a66bf8632814b006c2c640a389b2015e02b840301a2135c051805701ca036c0528999016a02a44f240a581461d7402b9149130d015e05180a51332015c4d080b3133e02d44f284d7015102ce05180a51332015c4d080b302fe1d741848105019d02ce05289990146015c4d085e3016a185c4cf40a5814a267c30680dd014602944cf85f5133614ac4cb86430ebe263c1848eb5024e033c327857f13263a7c2ab8994814b029403a80b3134102964c78075134202944cd84db132e028c3ae8993130e4cb469481650aee049c4ca86511d3d029603a86111341028e05189a100ae01d44cc40a389ae02944cc805701462682052c0a501bb01d44d040a5814a268a051c9a309b6028a068c9a100ae05bc4cc40a589b60292067c0cf014a268a067c127132e036c4c780cf133217d475a899b0c9e15fc06889951d3e264a068c7630c861bcc8748986819f049c06d898f0ec61bcc4c88843132a30944c340a59322265c39c89932746126406780d10ec61854052899901ba12c4424864723bd037630a87630d32))))) (q (q (q (ReplayFast.packedGroup 6 0x27c379807f010602049088d0105564da40d342299fa60a7c183832b067e02d20d3c07f010602049088d0119fa0a941a48d0682ff003c04f807f0106069c3b1864718424dcc495817f045225244a38fc50a3e218446d9135125908a6114891282ff1d8c323809f00fe020c0408609203205fc68082a9054a3954871422980fe020c03e822912de28bc7c883711fd508a6484807f010601f47e2851f10be218441c88db08220dc489a8930834f027c11481a7044325fc110894e834f003c11482390126026404f801d00fe02040d38fd30c823bbc14f86ed060e303c2ea8d030656357c65e8cfb0aa234120d3c083034e251c369894a847301fc041897d130a25d47e2851f10c2236c89a89408453003c126809f0a1608a44c28099010601343fd88e926ea260c28d8239070e129c48b85010e22180c1d6845723f908a604c809f009a1fec28d892b01060204114894b125a1c1c19b918484533e841148835233e24fa126c083010225f44bf804d052a25ea007c197001e02640c9824d04a323ec119424d85221d8c3ae807f049a25ec4be897f12de194c81f8960849b027c0bac1750525088603f808300fa26144bb896d1f323e8c732400f85221d8c3ae809f001e0a74149819702eb24ac0ba81a7810601f47cc8229106a21644b3417580fe25d44a0928712d5003e12682910eba440c04c8e6704a20a443ae824d05520e3c1168763013e08840d381ab012602640c78193021e003c48b801912560a140ba88fc850b01fc49d895925b225c20bac08300fa15e4850837112ba254c0ba895484a30a443ae824d05520e3c3b18093013e25244be897f12f2065c4b7818f021e245c0ba8960849b0a443ae87630e5a09340498099013e01340c78193053e43f4087822111f617f2126c2910eba1d8c39681a7013e0a74149808300fa065c6f59301050a093441a8fa1082228dc1b88980849b2164449824d04a2259a14ec083010225ec4be897f052b3f4444c88d9248e24e2149c083129a253c4a586d3032e251a148c1ab0de613ac39b42859eba051425183fe84f3316463c85b518e509b627592e884a33e7c4b8424d80fe020c7c88d8512a508a6041807d01023f247cc4119853e190448a8eef05ce18da051c0a3140a028c6428139023208a400e84d9140e25940f980568147007408c8067027209341288a191b1e22f4402829f014509461268067143232140c2824d0272046411480671f2e286a126c701190a04e408c822904a2363c45e880509b20a7c12680a3030a09b45fe810284db363c45e8d910da21b6a051c32b065a0cc417f8de5014509463808c850232145437b8139009a093452384e90e021c7445e8a3d15c6292a126c5eb08d21c6c463887502933efc051411980ce04e40a485e70bd6093408c8aaf05962ac208ccc8500ce17ac2f38139053e01341288d8f117e212424c88bd0dfe046417f832d14364ab400e4251954e0b2c554424d8bd6179c1368139190a01341288371049a28147008ad884db28cc126c1390596040a0a4c0670272321400e824d1432013450d8f97029206141ec8eee849b482438d88bd1b2204e40338c85033a28ac501804d0da228ec47a86870499094e2f58102837b39ac2858ac7037a240a126c1390e2e2a3407f92cd08d206748208a3305d24f646fe4229953a27cc0cb8be1045105ce0b981448493195425a424195762fc211fce6f0575088601586410b260a741104239805a3a649f742218c6a36fc31c421593f62622106cb3d0e6d08168c3898b15dd080e931810b0de10806379870f06c507de1b6928083eb01749d841ed9bb638520f4c1ed0bd607a417d41ed83da2a3c09f8ae483db179c2f48a8f03d304fc17e41cd8bd629d20e4cead01921d5416b86ca838b3b5c71d41c19dae4e5a0d9c7630c8e185c8f041898b0a07d4746891d1c3905fe7f781350a164962098c197026105ee0c98775115a23ec31f8eb105ce18d203cc3f100f23f2a0bcc525252105d624e852d1ba646ec46a887d10b6123c2ce41738a2a128483c8fc1032e3f741ad8e77247d02960528f5a82df056c9ac41658c3a3ca20a4c6ff0ad903ce30580f28217042c0a8413d83924eea099c63b0e3104ae013859e821308d410a40ff820629fa079d163082503963be86d9255d011611e8044807315fc840401d9412007453280e501e6049c0218a610072296c4f0924711aa22540a040e581e6049c0728a1d149a0f6c00e8a650086298451f8b01201a41fa00ec01d14ba05c450480ff0eba007452e871301e6049c0728a1d14b61814925805709ae28bc51f8843093204fc38691d313c229344238d6b10a649ac96840ff81e604e453140f393c2007452e858b008629840798a6311ea3ea480c8a650c9e296c9448a0881e7039450e80f3145e00e452d8371003a2974301858b0c82010c47a8fa904662994327868307b2282466f8fb7060e0c1446a88370822103404284631cbe17341388ec91b4623e41eb40f389ae19047b08043003a297447a876881cb010c530801d14ba03940b88a5b0bd6298c26b80e50086298400e8a5d02e2296c2f58a6313c23a4c5328a0901fe235444a80f30122050409340f3803a29740218a6101ca05c452d85eb14c627847498a09145e293424d80f281ff491c7878fb6812b212442d809481e7299426f8057147e) (ReplayFast.packedGroup 6 0x2f438780630df21c7445f885b145e028c09c87130dca28ac5188a33026603fc2f480a9142e0bcc5168d851b9e0f6423189db0a2e07ba054c2e715fd018e05e80a302721c4c37c8739020a02a434c871d118a231c3bf887500c6508c00e8a41143e171c3548973288a193c174851b0a3a07ac4f181bd01b90b9e1b68dd080c7041405e81390dd2018a054c0bd014602a409c81030266293c3a789e2815304e438780a9026603fa054c1390e1e1be438e88bf10b6296c054863b01fd02a63728103148219bc0544105817a04e431f82f301461be4173871d117e231c424885b10ea041456b84b106da0bb4520834b13c50bb605e80a3149d041605e810502710b9e05e813905e61be438e88bf10922b541b682e70dca3742173c0a314b5095637286e905cd02f63878713003a28e412a80ff05da023405e42f38dca1b9c318874b1f9502f6387871314ea292453680bd06da151c51382f308c624dc05c42f38e1e1c4c53a8a490a8e289c32686e505e6213443990030ab204540f5900b13d50bce3bf892f0d46505409340bd817a3712176c6e504db184c99642558ebe1c3c524801d0e2629d437286e913fa191c17c8a6d0af209b409394130c32289c36786c705ea3cd4327874d1d3e095452b42e79f4a1d347d442db8dca1ba487e829f288e1a9c67942d98eae117c3aa425583360ca203ec60d05b21834028807d0c964c340b88cc712360be411e82970576095463789f884ab114412a8a6885b31bb499640f38c1a05c4022891b05f208f46c393e480fb183499680f300fa161c30690850296355a148c291153101f602889e70dda160c37286eb026a014430690850a561bd43d4927505b21cbc3b184fb02722c3c03e42d98b06014437687a90c1a192ca1f42d18ebe1b1c3aa8c7d0ea50b2e00d80a5026a0f9c9868544857b16143f085a2826716143058fdf078a04ca0fac2a721e5003e00781f48023003c008413b801e04ea159c00f25310ac60078e1e855f003c74242ad801e1b0208fc00f023d0a9e007876e8547003c43b429da7f229d214ac9e7048d0a4e5628ab31556380c55a42918a3e14b454542798bee1cb49cf41ff83be078484e40dd81ba295452c80dd03fe014452b84df09ae136c13c81b308c6286c5278a3d00ae28b402191d31bce3efa13cd29313bd0146321860b05ea288c3af852300a202dc55141ff83fe30140ff827900ce2bda13cca35027109b631d866f0f562ff20ffc1390d0e295206ec0dd14b1015604c805481bb037452b826d00ea293c0518067190a04e43b08a1b0c823d8451e81ff145909b602385eb0bd209b45278a5122ce1c4c797426d808e17a433f8a5081bb135c387861b09b61d749258a3d145a007402b89df1d2607cc50d944510de21248e98dc501ba293a126d273025d08e60eb8eb2844305dc101cf09040507e634c85ad0cda011c2f841a982ee4c1a0d3cd770b6635a20b3c4511705034e52b91a321ea213442888390f8a104420680d3010a061453f89eb1142298c26e851100ae06e40dd81eb022a059c0b080311dc240c20c4d2c31e321cf2041c09513ee21bc7dc407d8daa355453a400f91ee01f445f8d8b001d01fe6858c1e80fb003c642885b00fa01fc041804d120a13b4484406380c61ee20bac4ef0269020614f8105031101f609c800f91e2003c49340238d0e1d7c2de943c801f09b411c800f00463a4c0ba807d1d72069a03ec1750a2e01fc03e8081018a063c6218eff03760a7c0fc840109ae3f0a0d3c00f0472008c749929302ea145c03f807d0102069c6218c4b1dfe06ec14f829717922ae46268c470682386c6228c390e7613144b641a780461bcca1e800f00fa02040d383230e4a316a0d3c4f30046069c14b82f12131069e0c9839f004505d6041807d0102317c49a8297031e356a011c4df0472003c37981a700461c3c907921119920a7c110832114e1008e0d381750472003c03e808103520934011827918c60a441fe92c11cbd0a46007807d010211349728c61189e0a162a8801c84f30c8c14f81b525ca0ff2126c00f0472069c0d4856b00fa05d4379822107fa1164972892b036a09341928dd70e22245c6c38b0104f1093603e808118ca318c39d8c5c8443397c14f933314e2116414241a980fe01f4040925922060a7c62141a7801e01f411c80830102317c49a8323031e31c48a881a725ca0d1462941a7801e01f404189350102317c1918c71031e0a7c11c81a71fde36240d28c67068e314a0d3c07d0106020462f91470a9231dc63a873b044105d60ba800f126a06a4041807d0de613ac0d3873682eb08e4007824d0522483c14983ff02ea06e428a8fc282eb08e40d48fef02ea0a72149c29f0d4e1644538429187fa397c14f8a71050b063c679424d80fe01f404087a325ca310c14f83fc8473003c03f807d0102142c0cb8957009a24d40dc8c4305360a5c12688e9050a4b9426b8197126a01fc040807d18860a5c1268957032e24d428581b900fe020403e8c4305360a5c474828509d63f0c91f8238850b3a9c09283f31b79093628581970372193474983e91d4e05fc97182398a16065c0dc8957225613f481b86ef0576376c19441a78e4a31a20bfc50b03722fe40ed8746801f1bcc007817f0eba069c04980990a16267487487fb055614fc1bd832a834f026404982290eba)) (q (ReplayFast.packedGroup 6 0xeec5db8efd0bf64ebc3b681cf03961c246ee40ef87a201065b3800d172a0d1c5d64017802e2c940208b1a81d70f1c00a800d165e2e545ba8bad01ae00d405f8cc10ace3db40378403084a1e2459c8795007502fe0068b95068e2d9a00ac3c50029021e5be944c80e31b7c39889510c650056038825d002a178c36f86dd010e0eec2ee408785f600561dd8071001a1ccc3958731017e03ac5ca8bb1176e00dc1a78087168200545a8817704ba03bc3c48f7c81df00345ca80d7176e1ccc37986f71702520c5e380ef170a356407b814d260e49cc05c40ef847205b45b34087801a2e5406b86f704ba05f45c090371efa03dc3c48d590f2a2e1404382a9167100565db80ef002a09745c0401582b600345ca80d720421e1c0098bc30f6603e400a8f1d178e3c7c5d640ef8dbe1b7492240eb84ee01c205fc07104ee2cba038c071078a2e6a038c071001a2e1c5908ba7017e2e947bf87871042513c068c3bb173902fe590807104c2000c1de800d170e035c5d39483173901c600680d10776114c36f873105c602fc15480eb0c7201c434840eb981e13742b7818700ad02fe171821b077602fc00686e30e561cc415b8bc921b2048471980cb001a2e1c5908b371efe00dc3c48795010d02fe12c80718b5a00345c38b21173a2e7c01b8a44802f00dc01a8b6c801b005c0ab800d04fa01ec590827316d600d403887890fbe099c1178002802f005c077800d04fe09f41338273017e2c840018b6b041600d41e083d10796158c1738b9d17422e6c5d184c501b20d3c5a582ad01ee0a0200bc00d002e09f413f80ea830f07740c340eb96421ccc395873103ca0834075825500ad07965af816d82be015a00bc00d002e09f413f8b20802f015c03486f7025e0034379816d002e13820b6c27d17a1005e00687330e56005c2ba81e504fa061a00bc3d1001b0034784801681d71ccc37b93071a65005e0b6800d002e03ac02b81dd96422d7c399872b0dee1cc412a815f03ba0834080824c81d71bcc5d286f50dbe1b7437b826504e2000c5b583c3173a16cc2ee8a75148603ac08289c7135a27342cd933481d71ccc37a8a4305e607c41e68b4b173604fc2cd8a9a802f1bcc0068ba502da005c0f7818701d6099400181e914ea08a40fd41e9801a05b45d2801703de061c37a86df0e561cc4023815326122d2c76382b903d107be0068056802f05b40068017030e015a00bc0170dbe1b7413292a91d8d061e5af87330e561cc4590825502be3c04106416d8dbe1b740778187017e07ec0b685ad075e2e742ee922b04b60994229845916d62c845d0895b173d05b60778187001a1bcc05f8ba503de011c0fd8437018e29d4114800304b609945b58b2105f63cd41058ba10a9e526406c8e8b02d908a62d985b1173a11745d341fb85da032205fc7330dba1cac37080c503b607540f68ba309fa0bcc0fd80be83df1b7c39893090de6061c5d280ef0dea1b7439580c905723bec0464187801a3c220b6c6f30dea11cc34c808c8177055c59788bb1671003639986df0dba1cac37987310dc205b406380bb018a137400683af03de0eac22a845b08ba3e4c43484fb02720a12006c1870272061c082816d018e1b7c36e872b0e623bec15c800c830f05b426e818704521b7c398941884531cac15c86dd0e623bec379822905f62f0c7a086d48573031405d847e84531b7c36e86e30dc20fd4795418782da1b743958731030e116422b844d0d8a48ac3a982fb0571061e0b686f3030e250c22f922b14ea0bec5e38bb70b6a08a45c042fb8dea1bcc046418780f605b426e80c5018e1ccc36f86dd0de61b8427d82fd07ae11841b682fb253a177436a818685f70be43798a750dee2b3c346873901ba0c2417d830b1eee220c51c430b8de636ea184c6f30dea02345e142fd8dba1cac3798f35021a48ac3a982858daa2c1c5e2416d89ba05b4679418784c62e8a0b6c0b7018601ec0ab87330dc205b4131826f050a376c7a581e703be13f40c3833f017d0bee37a86f315a22ba20c3c1e703be06fc5b28b4f165a2d5c73f80fd030e1e1a142c157050a1b8c98686e317562cb45bf8b73006a0844194807120221e1c5a78e23058d02fe37a86f3017d05b605b80c30e661bd436e872b0de61b840b681ed1c4e3b3c27e80bf05f505b60b6828505f71b8c9868ba2850b1bd436e86e30e561bcc28d87570652066c05fc6d5014602fa0b6c0b7018601ec0ab8f4b03ce0a141dd83c516422d2c5d18b9d1736111c0b6428583ce2d7c5d182851741095612a8b4a85e71bcc05c40178dbe1b74063801685db1b8c16b924085cf0f441e583c1173a2e843e88b9a85731bcc3468b07178d0956590815d16bd003614f800c8453098c5d241ef9166117462440838a3e020a0dec51f0379020680c8080837b126c83741058e2e041405c4133860a3a02082c139016b0a7c32080990572397c17b823b016902660498099016b08a40c9818f0169008e026802281530be432392d51d81018612a8139020a018c012870f0e2629d43b086dd01521a645368a57024e01840468133284224a45134133a87a02e2054c0630dba204403181390e1e009408280a902662c345828afb15821c7c1ed80d2826714ac03141058e1e018c3b0830d13d502a638780a9147102f628888dc8153018c3b08139190a144436e88dc80c7) (q (ReplayFast.packedGroup 6 0x5e5d18b4b0022005c26280d0802f00040088015002e055c1dd83c5173a382c5cd40178de61bdc5664015965a005458b81d10022000437986f7159a055c1dd83c5164e2c9426284471e5a209c6e092ff002d005600880010de61bdc566817716410046000800d1d850006008805d030200340208047002a01740198001283a055c73e87890fbe0d2403b404780220054023803304ee0d24a128b6280ef2d6c1178b5880bb3c24008c047001a0054000941d00660104141828b0bc6181c02e8ba100060b0403c87870f121e54008807717460bcc04381ad27822cda043c7330e561cc410693ad010d01de21e8076810f2d2c0ad8056802301e400a804100660004023800d0516181c02c801080f300540208001001a2e84169876b173501de02c8e4b05462d4c0e8930716950176006941d02ae39f43c38e2302ae08b437a86f305d62e8400184dd00ba29d412794110e0208646cf8a6680bb1a7c37a805d020a37f41a18d9714dd017637989eb14c622ec2348b37013e289a008c2eb0f0e2e845af869f00220d1c5d38ba31e3e2e62023c6f301fd005ea258b1480031bcc07f8001164a00cc0208b1d0582017400a8b2b001a1a8434f8b2f1662181c0238b29080a021c00b81811641005e00a8b2b00022c940238b29080a0d4421c87310e6610ac01986a1165e181c34f8b3100822c74160805d01be00345908277002e2c6c03c8b1500ee021e58c8a5f165a3c7c59140798422017437a86f30dee285c50f80572842288408b810503ea0ac4514833923b501de00a80010e621ccc215800d0f3e0aea023c033002a2cac3508b2f0c0e1a7c59890d9008e003439882b4808f00cc00a8b2b0d42503a000c015165600cc00086a100ee2cba000c04700f22c4c00a8b2b0dea1bdc11a80010806101c76e8ec916510006006873100f20054595803301be2c4c0208b1d05820bbc3fe87951006211415b9365011244ec21c800116622ca42d690d880f3011ca07801516564dec5948439008e00cc0208b1d0582037c37a86f70d424d9417784030ffe50247238359164e16cc9d74077a81a011e020800d07960a1a019c015001a2e4458f941d00822de403b8033170e05f402b4033801a2cec00a8b91163e01045bc941d00f200540068b91163e01045bc941d00ee00345c38033008e1e243d68177169203e408d407980ae01de02387890f2a1e1c02c800d0e66055c5c380771676057c0ad8b5d169206a403c80e3270a2e24166813b172636a42b1939c80f31ccc37981bb017101de0ab800d0dea1bdc7e18077166a00c471a80891716100c293407782ae1bdc097800d24de06b40808b5d02ba2d22023c00d0dea1bdc1698b8b182e01bc73e8b350066055c59d8fc3025e027c2934041801a0104023825d010d011e00a8ba10082361c0068731056a0104006825d170e09741308ba500e21a843798a7e8083011c0208607001a005403b80470b5a1cc45df80bb178e174c5db83d7174a097403c40bb81762dd412e8ba4817700d434f822a80f30aec5ba937b006a3df45de8ebd1c8101de023800d0c0e2e52023c077001a011c12e8b8680ef01dc0068047163e00545c885e30b5a2da4a4c878f051a223c05f4077801a011c58f8015172203642f185ad0e621a6c5cb85d3171a0f5c03b825d16d200d47c380bb171d01de0068b87008f16b400a8077008e1a743508bc10ba62e8400a85e317660f5c006941d0e62097403c80351f0e2eec05dd37b0575011e03b85ad002a02ec162804704ba02fc006941d0b5a222444888210f2201bc786800900f22ddc45185d316dd011e05d82c50b5a01dc00a82571742011c5d388891122174c4108791173a524c00488a2817716b403b801504ae0034a0e80bb008e22343ff82ee808f178c2d680150dba1cac39885ed0be204140238c8501463bec66d84dd1d9a2d7c0c3851b068e23444e940bb8de602ec05fc5f10bda028c26e9354817722443c8807302ae0c7203ccb7104ba2e8203bc6f3002a2cac35080fe80e31b7c3988105008e3074734403b8bca073200ac015001a1cc403880790076114c17182bb056a039c05d829f00ed02ee36e872b09961d5a01dc3bb00e200ec2f18015017501e61dd80710076005403c85e301771b7436f85d7001a021e398840e80f3157c0388c8905c6021c03c800d0e5601c422880150dc61cc415d82b501ce048453e407988a21ccc370807720c601e42a140878dc62c22038c03b0bc60054075403b87a22cbc00a83c5002e00345ca8f7d0f0e208406b83bb176e00ec37986f700e2157c64484e1178e520c5c082e10b6e039c05d407187760f445db83c517620d3c37986f71786111c1d283a3098a2d440f1807105ca11f42708177174901c62d686e3010e40446c3832c807700ec1e88b2e80832cbc1358b20807700ec2d6800d0dbe1b7403883bb078a0f442ee8bb724562ec45ca82e3069e035c786878710420e942238bc319820102038c01507a22dd201dc03b07a22eb42b780be80771cac36e803b0eae005400687310576303c038872b0dba00ec3ab868d002a0f440068b2f172a2dd45d68bc3178e035c01a82c303a6112c15740eb801a0a1a01dc4510a36005400680eb002e0f445d88b2f172a2dd45d680d7058603bc0788567092a100c03787870f121e2c41088170f2a00ec59c8c0f177a) (ReplayFast.packedGroup 6 0x1b403d9396809301b40ec80f1041601ec0ec806d01e20824323810105c201ac0d88049051504060ec8f3481d7191c19e89bd00c63b02036c7670ad201b206cc0130252053409990b502022f7c04440438172006e32385150086027c00d8c210a8604d496f80d9047e03aa021c10300fa000402181270af604140a68169032e243c0b984d902fe0a540d68057063a0cac0f98d1d054a0d0c68b4169824e004c094849d07b63d5c17f8013024e02cc03a810310be218438283db1132236c3a0900f0c4d059e0b8814480030004536401180020042069c00101a505960008292829b000410240b3800202ca067c001019d05160008a7482770004569413980025082099c001159d04a600086d48247000424441218002248a08dc0010bdd045e00085f2820b000452441038002289a080c001156903860008a12817b000451c40a3800217c2044c001158901d60008a82802b0004541801501fd00de89580128003321403a8105006e000453780a3003900de0448105000229bc05e851102060344070804d006e282c08c82ff0dda0cdc2b58fa923b6193c533873f04861e0205ec103024e194c0b283431e6102260448105003a000403a8a6f014737d445e88c71b2221d40bc8a4080cf171c918928a800302f4000403f89ce3cda000c0a3190a0224129803f020a019c5148101007e04e464280a30002019c72e88bf10b6013408c801307b23d4c2968a18820300fc64280a3027202240828067150a2aa455692890caa193c9a98aa6807f321409c80a301120414033804d006e1bb47d4864f0202045c01f88c5117a1dfc6c88a37239e28ec1a18f9a822f3214051808904a5040664280a30112094c0ce40eb870a03aa07dc1d91bb63aaa07bcfd5065613c40ff81ab033d037e06f939881df31ec00940ad8c8e02b204cc0990b9903ae1cb8be281cf23a427385a281c3027c14f85cd1cbe1dd411d82f11d32337a05ec4d10145000600080bc81bf00047aa40dd80021ac206cc0010861034600088dc817f000427440bb8002510a056c00121d1026e0008d9a81130004880408780021fd203cc0011b5d01de000943c80e700047ec4071800249e2036c00117d901760008f1a8093000435e404780021cda00cc4d7008e0124268805d0712193424285130982240437584a500da006404f90f9233633741508d5e80db144c1c4864d090a136404d8b11252d0176024809f00920e24326804700ba04a40918433180604e4067405d800204a41c4864d0a2600ac04f919b054205ec0994049990a033c023c047009202e400084a10712051454e812314a63ba2024c01b00b9011e023809f141e0004023806d09a211da023c00100da1c540398389028a13646ff8df700922fd43268f5513fe011c6d183d1063a199a024c001028a01245fa859480db0e245fa80730272134425084d90712144c038864d1ede30d44ff831d00ee01b410a81971dfd01de0b48e3a80e300040398389028a1364250804900e203845fc8f8b084624dc2ca87430aad01ce26c838901f501c62508389028a1364289841b01c21402036c3891a3e12b420189ff18a20f4c1dd803d17d63484056849e80bb193426887691c59011e1e989fe8083075c0da403f820a3974544871a8067142400940178c7a162467840138026135c5168a0701ba0cdc51e801700ae04fc72c8032806f0a7c32083270bb2279c1728a968067136c00e401789be004a00ac653024d004e00a800114ae04e400989df014614443bb401394ae04e452a801714ae00cc72e88bd1b22005450392891826193c009403393be02d452c4015802a293a00bca57002a17ac527401580ea295a009d35314a100463278655053900360f3853b1c2d0006006800100f63c22006c0010de61bdc006807b09c10036000858f001a2e1c0098ba101be00442a780010dea1bcc35083c3079a2e745cd843b0d6a11cc001884104be391c5b586650b3616b40388b0480270f4c0004011801a1cc46e540018022004c000800d0e561cc476186191382114400a86c680231b8c19480130002003436e872b0e620784008845709f2005c9bd835f02d6123461d81c924b212143ad4017800200343988017056d00460008011002f18640098001001a1cac39886cf0d8e124416f81668023004c3718001002e1b7c36e80111ca61cc431c803300da0c9a008c001001a1b7439587310022370c1818d8704360ad2008c0110002123400984510dc6152a00bc3bb002100561728f168027005c00a805900220004006872b0de61bdc398849107a20eec1e286c700262e4c5d78bb51786035c01b834f1efe1e1c3c4878f0f161ecc44781f9007e2d3c566817d03022cfc5b280f902de070c1a38f75054e2eac38684c3041e0c0417282591e6a2dfc0ef82c104322d5c77e8f57104900fe0068b931dea2eac1a388cd16c9004e37986f7159a0034398872b07a21b1c1e283bb02ae05dc0be81810082035c01f80730f1a1e3c44781f900262d345b0834717520b9479a81df0f762d52009c0730f161e1c06b8059088e3c540098b451686071c5858d87168d00fe399872b0e622edc5d88b51007e2d02020c00d17162e345a48b3b007f111c262803e80670034000872b0e62390a00bc0110002005c0198b5f092200345c3872b0e620f443638ef5068e2e62019c011119a)))) (q (q (ReplayFast.packedGroup 6 0x3fc081801b003a11a4000801307b6464c08240018072041400d801d005a00040818015004603fc01280bd027248d2012c015004a00ec3278011017212843899047007e243c405923e8077005401180ff0206006c00e84690022049c016800100724b0c44d883b10ea22840a48138807300540128713004603fc081801b003a11a4008812707b20f6c00980b909ce2444823912f0a1604c43a484970dde146c02380e105560a6c0829261010e255c0928056804b005401180ff0206006c00e84690022049c01680010af60514046865106762b9c8e0813900260f6483c80b8803700b400081030022049c00a802301fe0094009801b028a02343288335019e02f200dc1030022049c00a802500260f6c01680010036193c96188971096041406791d30179006e00a8011005a000400d8735101a040c0128013042e4794082833d067e146c24e80c90166217405c884b19b6516c08a84d1096e02f2016c1670c96040c00a802301fe00440938651005a00742348039002600ec84d920b07b20a3c09880b8807700440938103002a008c07f86510c9600b400e84690072004c44a88a90b8e178c07380b8807300e444d883b03ee2fd2016c015003702ec05c4015802a03fc008801a802b00b4081804f00261a640268001002a004405e8139024e0f6c069402d809e004c03a804d0002193400881270086007405c809f025a00ec08483e509020e3401681951f12064c0628e16809f013c0818091024e013c0818075009a000405c8019017a0414382849900a5013e271840300a201d40a28655009a000401d81030242005400880bd0272049c2a3893d1b72230c43f846908ca11ac0e982c90565005608180750d3201340008011024e00542bd81050e0a30fc0098051009e00ec26888a700ce0072028c10300c61a64028810500ea1344030801c80c701340008075017a004409381050e0a126402980b880c311a453940538af6050444b8899113a236417f80c11ff1014632793530029013607980ff02e2301432580750d3202040a281270afe19540818105187e004c02688d907c646ec00e851b11823e32026c6550afe30fc009823d0c962264900920b07b20a3c197813111d9010e02180bd232e040c04180b88087465c00c8102803702e400d804d1222004c011864700e6010c05e801d024e01f4000857b00ea03843838337037a470c6f6404d8036191c039812700fa00042bd802300ea0f64052813506d20d8428d9103070e0ca40a286e901c217fc383861e80230a7c00880ff003602e448a9333065611640c78d890b52024c83b4011817200446e3804c8023004405a807480232354320829f00223edc070404d809a004c43e885b00a201d487d810480a3406400088f501324cf40a2404d809a02e2027cd9111260622024c03527d2084c0a340238092185c02780490bc61d7c0388c2100c21834056801b004600040098757024e146c05e8ec50205013e0248617017101263af80490c8e4782024c049095e013c374812b161d013e32382f5009212bc16886bb1b0e1a3c15a40498a561d7c02780b7018a0cfc5fe80bf0332012402892b70dde1ba437687550d760f4c1dd83c5050e0dac6d1405180a2135c05c40518a56013c19f80bf0ebe01843aa87570d76150477c8518809f14ac79a80c70cfa2b2c19e80631dca151428380be809305d420b92568057193404d401b8092006c4de80b88037012400d852b0085006e295801b00922ff400c864713ce4b24499804f1842013408c802b07f1013e8ca84cc80574c449ca8295259205140158029003e128c1ad83f7119602842ea84d91eba04a428a80dd063a069c02740498036191c903801b0a56012419f833d00c602a405c404980a2006c29583310092014c30682bc80a701d49888145000208b42bc8139003a168405c887b009a36443818012809308b4028801b00920cc4093807d000202e4029814500f606140cb806d002501ee093807b002601d470783db020501ee2bd81310a160f640dc8e0f010a022409d90a080a7014405c801b00a604c489691cb03ce1804953405380a208b4093807d0002004c029818500db02f4081849b1549014e00d8053065901ae18383ee80a7004c093807d000215ec295822d00a2006c198864705fe0be415b808500a6004c0948123029a41ba029c57b011204ec56f4051803614ac02480b91dfe426403b83210d8603c200dc2f90646012400d8eff0171006e05c8619053e049c03e80010af60c8c16e852b00920cc4323801b055206e439785150a16014c12286cf0c9e0cfc23180d88037052c30c829f024e01f4000857b05360c8c147852b00920cc432382bb010a024c028801b00d6079c254801302660534094806d0c9e1b240298463036e04540b283db17ba41ea036c57b230642d4044406b8a56191c15d80931fee014619f80ea80930be477b80b900920cc43238051067a0b9416e806b0d9242649c6806501e606c43cf81a30bc608b410f80010306180401481450baa049c657807480a3012403681d90c8e01ec080820b25ca038c07d82b71cbe08b4147812702d21d7c04b80510d9603b400041699cbe191c15b831f01e23ce40938699026a4b4400981291ade35c46008c6d07ba0f6c01882d4820301b40ec81fd1d4e03ac4f340f19e9a0b2c0ca407b83b2) (q (ReplayFast.packedGroup 6 0x186c26b801100061c9465c83d719662f5417480d7000e328414382c11e2a16cc76d8cb70892110400c8cbb196a321c76f835b19565024187841f049e172c74740078002186c65c8cb3000e035c001825d193a00d403787870fe6004c2d680a31f0e1a7465a8cbb06b600bc6518e51083a01e2009c00304ba004c64e40178002000c12e8c9d0c3632e408d85ad0027361c0178ca280230004001872719722f542cb80450026329400b805b1966001c08d80110b5a328412e8d870091005e000804500061c9c0098ca50b2e32e4392872117aa021c6598007023600442d685af194232ec00b82270d19001e06b800311122244711879100de001c01a853d193a09746504087800201140018727002632942cb831b19722f541da84db184e32c47bf878f111e046c08b85ad0d3a32ec346845d0c421a4498a8240809332740248ca280b700041da91648027004c00180010e22098c13790e1076a48e2009c5971972000c0098bd504de3e9c0018263194209bc64e8211006a0bc411887e51122046c00885b119664e4c65d401384f6000a006c07d001a01a419b8a050a4a12642a9886f109212c4000836d001a0cdc034800313ae2fd4505872506e201dc500400d8002021c009800d00fa000c6558ce9014e016c07c854f0006055c0ad8159180e34ac1e6827504d24e5c6bc8d3b1aa6076c0ea8211023e35ec68687cb0a3e04f2043c7390152055c0858678803305dc9d640138002000c009873903c60c6c043401380fa004c00c80b50662280c605803e816b0004001831b00ae07cc0c2855910de216c838803e803302d400c4013802602d6000831b0005004e0098019800201f402b8fbf13ae0b3c43681270366364492389e88027003403e854f0e7202d402b89e7016e00f400c8add0025006601e854f003102de2a787390a3e019c65b8cf702b2056c69889f1182902d6198807d0a9e1ce4001815713ce02d428f806719ee343c6118e74816b00f473d400d8002000c05380b5022a01f42a7873902ae3f0c09780af2592279c01e803f1ece1f0493993dd001a00da05ac0a902ae04bc03e8115015e00f49428fc30a9e1ce46ab803f06521f04377801302ae2742057cde9140601a460540a98002000c053c31b00ad022e01f832a80fb029400e4073807e01f2034c33714050156000831b03524eb4039405380ae38644eb40318026015422b824680331bbc8fa40159e7200f401f80531a4d000e001800980ae001626f8000800700040548bff02ae186c26d8dc90006001410392e525c600246b88bcf19c20ea40e881a1035a342463584d7076a03f40188fc31ac64f2c1d880150f0e1c446b687c70e52062c29a8c2c800b02a45ff80691a45000e000861b01522ffc1eb80031a46057c7908155194d000e0008d670c3635cc00285af1aea16cc00182e30b5a136c26b80b71b92055c97286950ec6011400c808b297a3382004c0a917fe055c06580cd01aa31ac6918f69035a0ea2002c00109b602a430d84d7016e359c1eb8d7317fe055c05a85970716046c444889110421e4400283a500124f2c0378c6b019603546918f8d04da3da43cf81a302250016000861b1ae6136c05484d7016e02d42cb811b11221e4444587c907ae0e2c6b38dc917fe02bc0538447088201bc6b88d6d000a3cfc9dc818b1a1102de0548bff02ae081c0978d2302be329a05ac0010152186c1eb8bff02ae022c6708155194e057c5e78d2281170004054861b09ae2ffc0ab813702ba0ea469181ad1f861b346358403011502a600080a91a46136c059c1f3003902b626b80008153000426d80e902ae4b9498a939718223b3c0ed8ce11a1235c41e683c31ac6359c1a784c5088e0afc1d1406980d2055c0af8f21270e329a052c4db000102869348a2e813f00cc03c409d8a36147c042c03d0109014e0298f3f007a00fc19486ef00a9026e308800080db01b46928c00813300046c3880f26fa3c1204bc03f065102565238a8100e22842049c09313762712049c52d0a3e26ca048c6050001023e7b9827515d5023630d80008113147428f8a4a80db32a47808bd680a7022422740518c7e01b402980511d3623840644089818637ea033c1e700cd010e87682d91e7d00ee01d80430025008602a923f0025007e14f8327060a0c1c999891508b20cac044808d009e007c04e8c02803f028400f8020811b0a7c19383072666245422c832b0c82043c9da857300a63d62044c29f064e0c1c1958915016e023c9da804d1d31021e07a8678810b00fc0094083830a3f1c01f40818192113c0ec807da352004a03dc25d057501d605a812680c300fc01e806080e7498c00940419d960634020867280e3149419b80e480db00cc029806080cf138c2a4406389c60ff2009c4fd0025018627f801280ab1404009405387e2004a028c1910025013e0cd8012809b0fdc00940438a72004a01fc197002500f6285801280771414009403984760152016c223044900ae26d81c0804b1d74100401b89b63a1a00cc0230d2d005601e8800802316cc08d400181720054000802b0022006405e801d0c9a3f740cb81151dfe041480181eb109237c4437851b0ab21fec23182988023004c00880bd002a0004015801d020a147405c809510de154c93d846303d6065480583d9022a4752008c0190003004409380150046) (ReplayFast.packedGroup 6 0x36c03b89dc808b0064021c07713ad000e0028003133e029400e81f31422036c5234003814a0074001800500ae02b40f9804324f621bc438884910aa493c0a18a02808707cc0568a2b143251144378bf510924932001c0ad000a02940218057003a07cc0018a2b13ba286402d8074800702b428e927b10e221549278a0314020dc40014043814a296c021851d1481010e0568a3100ba015a020c1f310263efa01cc64f0cba1ce40938641059e4ccc14f8fa900d61bb447d8cdf05ae0192016d0fd26663ea414f92c10dda511a000c08f000100ae02a8000802f005c000402984c6000200dc26f0001004e13a80008017002c000400f812200040c0800f014a081a007c0a500020604972800f007a0694009801b014e008614f832a803701bc876804480270074000800f0a2e05c40098093007a06040d881a5109e1cd405681eb0036010a009c0010302003c0d88517109e1cd400983bb078a38ec92e803900820be403d85dc803700040c092e500c6002c5e780ad002600ac05181ed0576097411d86730bba0ed400d805709922864500851d0169006e02b84c9142d003e0008171015a002c0c092e5002607ac068802d009200ac03780a3003a003c198801b1462008487680290c9e049c50b8a2b0af63a7a010c03f236a3f0c36683fb073a018428d855510e2202442a80571406140c515401b8036008428e8a41024e016c50c402189361554437884910b612cc8258115030a46d200dc03f236a04547e183fb0042018424b851b2001003e00780270036193c028851b0aaa049c437889500ae016402eca0b016a290202cd28d051e022a028c0270a36006c3278a310aaa21bc44a8bcb011501260248001030200b40b880ad03d6497400e8043816e010c0068a3a808715644378849001a28a452591d314dd00b6000800b00ed00960c28773007d003e05280190086009a001c46924a900060028163000608f4001809b00020094028872d001e1b942d383cd051200b433340518006000404d823712c616aa001c005000500de024803d13b900be01e80488007015c052801d005e00dc00180711486023439c8051012a024c17c83d301320a2a028c071148207cc39c86550bca020c45880b8806f029401b801d000600bc0568a050e72283450182490129013625a864f00b100de02e86e9005e029400e8a0503e63ffc4eb83310652025c0c28e2e805f00dc052808d000a02b4012801d00ae292c5378a15147607cc09f80b519ca330c28d851d13da17949728061012a04d4026802e806f000c046802514ed000e0368009006e01f40098091001e1cbc0438025149628540f980a5000a009409f8ce519864c5410389d125ca338c28e80510d26339c04a869b00c200fc0018af9010101b6004803700fa0244012806d140a020e0f98707066e3ff428f89dd013a00fc3778c8f1dfd01b60f98091004a021c292855510da364461b80950ca602440128d11024d00de0488025014a021c03e8005015a02dc00183bb15fa4a9c92e906307a6004c007872f00ae02c4581806d006e393c525808324e500de5e880b10e76147c5798037021a40dc2e140b7816e11a44c780bb88d202e650c8a2900e2280205bc09500ad02d624c8c811be502a64f6833713ad029e9648f66800309e400040a3838a0002015c02b0001024e0d98000810f0874000405f80be0002037ced7000101766fc800080b7210c0004059901e0002024cfef000101169f38000806b4e94000402f86220002014c3950001009e84e8000804b3724000401b9bc6000200cc75d0001005e390800080271c4400040118e1e0002007c7290001002e3928000800f0004003861b1971001e0038cb307860004008800f194a2f540038cb300061c941da8cb11efe1e1c3c787f31c46223c009800b1942097400b859b1939002e000800f194a2f547bf87890f2a001c6599395196a178c12185b1050e32ec22e94cb00520d940d982331ef21a34348800b067a0b7c07b805c8027001c659800f194a028c34c869d002632ec650845d0ef6328c14b9342802300040078ca517aa035c02c80071966000c18d85ad0e220ebc1d68725076a32c47bf87870f1e388c447811b0146166c34e8c9d197609742e48ca104060b043bd8c87049e328c1878cab1dbe32dc0e89057196a18bc728814f013d001e0078ca5073a001c0078ca5000609a413a8ca1193a0b042d98e450fe2224408d859b079a32c2007c00109b600040018263194209bc64e827d1972006c3c38e2317e632ec00c821104f60c6c012815302a24eb49c281bf004e32dc655800f059a110c12587210022088465a85ad0c5a478a012c0010006098c650826f193a09f465c801b0f0e388c5f98cbb042209ec18d8c87058e32ac76f80251de20902012c001000609f400d8787190e098c650826f193a084471182c7195632e418d8cb7005e00d464683230642328ca5c85ad0b6600946594035990e32dc0e887c70f6603f4335818b0a3a265a017c00103a2000c1318ca104de3274108801b0f0e388c1638cab0f8e0c6c960809303be4eec646401b8032000c13d8bd504de3c3464e40198002000c1318ca104de327413d8bd50636032c06a8c95227223ac97293151ece3b3c00d8c8703b632ac6468cb7061e40d407e87e90fda1f246e0813d2176147414840078002))) (q (ReplayFast.packedGroup 5 0x2940ab801700122f3c00780030002007405382070d2a0254005801b19d604fc52580391485002e056800b012a055c5e78ced02b604fc6048a4b00ee0f4c008800c802f00240018001014a007400b89ed00e2277200bc11503e6005452587071ffa147c077401583e6036c077400980020294004401188d24de450c4009803a28540f98fff1409000e0528002800f00f403940038002000c00389ed00120cdc508400980020044093801d0006001c0f989ed02220cdc5024007803a004c19881570166001c75080091501004e0568069147500260ab833109e6001c059801d0012118c23480130c9a0a6449b837f1aad004e96d8a28801302b400e8559015e21bc6c18a3a800f02b40044003803a07cc00a80110002004c4f393c502ae029c964801d024e001c00b800300ce006450a80db149500663298d34800702b4053803d000600fc018810724dd005e04a801c800f00049e280ef2016326464d806300ce12546498c97000e0f6c28f869b1585005605681570002004c00889e7278a029c00e812f03e6326464d801b0129004e00a8013003a00440ab80010016005c04a801903e634b403b801b017634bc0558d2a80371a7434d8040803302b47e1800f25ca06bc1d88bfb00ee037c92e86cc802b004c00e81570002002c03b809501720054234803d000e00ac92e83d318fe32440ae8bd2802b00740448f3f1959004e056801d02ae04bc10381f319210046056800102ae0044178802900360bdc66f807f0b9a00b416d86ef0dda0c1c353823324de33cc7918c2d009e00ec00e8495016e001a008c29f0c82000472f801100be00d47ac92c9003d004687e80131cbe012c14f8001002200540358da304a20d6c1b08782802b397c14f8641003e4b244f38f591a221ec2008d0fd1cbe012c14f8641266618dc2ea92c900d63d64210800b008d002604b86ef002a0212001c03f007a06e2000c0ad0002002400c80a5003a000c5088a05140607cc801884910de51140218a008007029400e80010012000c00880a5003a00640f98027008a21244379445006501160568019014a009c51584b906da2fd452083710067027c50c4027815a00740f9813f02c21efc3e2884910f2400c05089db00ee285a008c0ad146e485452340018006001408a8001008a27a2000c0ad00920024052801d022a000c002801100320474022820713b6014c4ee81f3016a333428d802706620144019800113b22f642349445008221c440483171e2a0c4a028c0ad13b601e45fd89d913c651146f391d280930454001800513ae011601e80a501de00fc03791b48007001402b80030032029400e81f3008a) (q (ReplayFast.packedGroup 2 0x29400e81f30006285452580db005e27b2001c00500ae00740f9928f0006281419b8ffd0a3e00da001c0ad000a015c00e8071009a280a000c00500ae00240018001014a007419881150152004c04a800b000e0cdc5254007803a055c0f9801501b64b9497180068017285450281f30222009401081268013) (ReplayFast.packedGroup 0 0xa023402b80010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36716 : (runProg 6 (evenMask 217) (s36716,get4 s36716 0) p36716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h84 h86 h90 h91 h93 h96 h100 h107 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R (R (R Z5316 u26 26) u90 90) u91 91),Z799,Z799⟩,⟨(R Z1923 u69 69),(R Z6845 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u84 Z2699 84)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z5416 u26 26) u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z2067 100),Z7045,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2863⟩,⟨⟨(R u65 Z415 65),(R (R Z4275 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),Z5842,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2346 u125 125),Z7337,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u108 Z591 108),Z4683,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u100 Z1740 100),Z6442,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2522 57),Z7852,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5368 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1959,Z6888,Z1959,Z1959⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u93 Z1067 93),(R Z5500 u91 91),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2115 121),Z7102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2897⟩,⟨⟨Z467,(R (R Z4303 u26 26) u90 90),Z467,Z467⟩,⟨(R u93 Z1485 93),(R Z5990 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2405,(R Z7446 u28 28),Z2405,Z2405⟩,(R u108 Z3107 108)⟩,⟨⟨Z679,(R (R Z4797 u26 26) u90 90),Z679,Z679⟩,⟨Z1782,(R Z6550 u28 28),Z1782,Z1782⟩,(R (R Z2585 u54 54) u58 58),Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z909 86),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u7 Z1990 7),Z6912,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u86 Z2807 86) 126)⟩,⟨⟨(R u71 Z329 71),Z3860,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z7191,Z2187,Z2187⟩,Z2921⟩,⟨⟨Z509,(R Z4359 u91 91),Z509,Z509⟩,⟨(R (R Z1604 u91 91) u96 96),Z6162,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2443,(R Z7578 u28 28),Z2443,Z2443⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4882,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6686,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2645,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z5400 u26 26) u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2024,Z6977,Z2024,Z2024⟩,Z2838⟩,⟨⟨(R u71 Z361 71),(R (R Z3986 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5797 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z7252 u28 28),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4595 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z6322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2486 108),(R Z7738 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,Z6757,Z1894,Z1894⟩,Z2665,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R (R (R Z5320 u26 26) u90 90) u91 91),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1931,Z6855,Z1931,Z1931⟩,Z2703⟩,⟨⟨(R Z269 u14 14),Z3793,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1020 84),(R Z5472 u91 91),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2071,Z7050,Z2071,Z2071⟩,Z2868⟩,⟨⟨(R u65 Z424 65),(R (R Z4283 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5866,Z1352,Z1352⟩,⟨(R u126 Z2382 126),(R Z7357 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4749 u14 14),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u100 Z1749 100),Z6498,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2542 121),Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z5372 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z6892,Z1966,Z1966⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z309 7),Z3827,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u86 Z1108 86),Z5714,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u121 Z2128 121),(R Z7134 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z484,(R (R Z4310 u26 26) u90 90),Z484,Z484⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6006,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2411,(R Z7452 u28 28),Z2411,Z2411⟩,Z3119⟩,⟨⟨Z685,Z4856,Z685,Z685⟩,⟨Z1791,Z6574,Z1791,Z1791⟩,Z2611,Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3864,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1143 7),(R Z5754 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),Z7197,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2927⟩,⟨⟨Z519,Z4527,Z519,Z519⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6190,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2451,(R Z7591 u28 28),Z2451,Z2451⟩,Z3247⟩,⟨⟨(R u7 Z716 7),Z4891,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1857 100),Z6713,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2651,Z3443⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u84 Z1004 84),(R (R Z5404 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2044,(R Z6995 u28 28),Z2044,Z2044⟩,Z2850⟩,⟨⟨(R u71 Z365 71),Z4030,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5805 u107 107),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z7260,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u121 Z2957 121)⟩,⟨⟨Z573,(R Z4610 u107 107),Z573,Z573⟩,⟨(R u65 Z1704 65),Z6358,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2493 108),(R Z7751 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R Z3315 u96 96)⟩,⟨⟨Z754,(R (R (R Z4949 u14 14) u26 26) u90 90),Z754,Z754⟩,⟨Z1899,Z6780,Z1899,Z1899⟩,Z2671,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5324 u26 26) u90 90) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6867,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u84 Z2707 84)⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5482 u91 91),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u100 Z2075 100),Z7073,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2874⟩,⟨⟨(R u65 Z431 65),(R (R Z4290 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,Z5872,Z1361,Z1361⟩,⟨(R u126 Z2390 126),(R Z7401 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u121 Z3046 121)⟩,⟨⟨Z629,(R (R Z4789 u26 26) u90 90),Z629,Z629⟩,⟨(R u100 Z1753 100),Z6514,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2550 121),Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5376 u26 26) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1974,Z6896,Z1974,Z1974⟩,Z2764⟩,⟨⟨(R u7 Z316 7),Z3831,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1121 86),(R Z5722 u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7147,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z2909⟩,⟨⟨(R Z490 u90 90),(R Z4331 u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1553,Z6026,Z1553,Z1553⟩,⟨Z2425,Z7480,Z2425,Z2425⟩,(R u126 Z3204 126)⟩,⟨⟨Z693,(R Z4868 u107 107),Z693,Z693⟩,⟨(R Z1817 u107 107),Z6622,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2620,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R Z5392 u26 26) u90 90),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z6936 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2826⟩,⟨⟨(R u7 Z337 7),Z3880,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7213,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4554 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u1 Z1666 1),Z6226,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7596 u28 28),Z2463,Z2463⟩,Z3257⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6738 u28 28),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z2657,Z3449⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3760,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),(R (R Z5408 u26 26) u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2053 u36 36),Z7003,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2854⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4059 u14 14) u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5817,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨Z2325,Z7266,Z2325,Z2325⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z578,Z4627,Z578,Z578⟩,⟨Z1729,Z6382,Z1729,Z1729⟩,⟨(R u108 Z2499 108),(R Z7760 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3321⟩,⟨⟨(R u32 Z775 32),(R (R Z4961 u14 14) u91 91),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1905,Z6788,Z1905,Z1905⟩,(R (R Z2691 u20 20) u36 36),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1953,Z6884,Z1953,Z1953⟩,(R u100 (R u84 Z2711 84) 100)⟩,⟨⟨(R u86 Z290 86),Z3806,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1053 86),(R Z5493 u91 91),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u57 Z2086 57),Z7080,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2878⟩,⟨⟨Z455,(R (R Z4297 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1366 u28 28),Z5970,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2396,Z7437,Z2396,Z2396⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u93 Z637 93),(R (R Z4793 u26 26) u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1757,(R Z6534 u28 28),Z1757,Z1757⟩,Z2563,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z897 86),(R (R Z5380 u26 26) u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u7 Z1981 7),Z6901,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z321 71),Z3840,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5740,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7165,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z2913⟩,⟨⟨Z497,(R Z4343 u91 91),Z497,Z497⟩,⟨Z1572,Z6094,Z1572,Z1572⟩,⟨Z2431,(R Z7491 u28 28),Z2431,Z2431⟩,Z3211⟩,⟨⟨(R Z702 u94 94),(R Z4874 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1848 100),Z6650,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2635,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z5396 u26 26) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2019 71),Z6968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2832⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5791 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7228 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z547,Z4567,Z547,Z547⟩,⟨(R u65 Z1689 65),Z6294,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7631,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4941 u14 14) u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,Z2661,Z3472⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3764,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1012 84),(R (R Z5412 u26 26) u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2058,Z7035,Z2058,Z2058⟩,Z2858⟩,⟨⟨(R u1 Z389 1),(R (R Z4269 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5827,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2336,Z7285,Z2336,Z2336⟩,Z3018⟩,⟨⟨(R u108 Z585 108),Z4651,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1735 u36 36),Z6406,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z7771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3327⟩,⟨⟨Z785,(R Z5036 u14 14),Z785,Z785⟩,⟨(R Z1919 u69 69),Z6815,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u100 Z2695 100),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u96 96),(R (R (R Z5317 u26 26) u90 90) u91 91),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1924,(R Z6846 u28 28),Z1924,Z1924⟩,(R u100 Z2700 100)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5417 u26 26) u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2068 100),Z7046,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2864⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z5852,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2347 u125 125),Z7338,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u57 Z3029 57)⟩,⟨⟨Z593,Z4711,Z593,Z593⟩,⟨(R u100 Z1741 100),Z6446,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2535 121),Z3339⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5369 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,Z6889,Z1960,Z1960⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u86 Z1103 86),(R Z5502 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 Z2117 121),Z7113,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z473,(R (R Z4305 u26 26) u90 90),Z473,Z473⟩,⟨(R u93 Z1487 93),Z5994,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2406,(R Z7448 u28 28),Z2406,Z2406⟩,(R u108 Z3114 108)⟩,⟨⟨Z680,(R (R Z4798 u26 26) u90 90),Z680,Z680⟩,⟨(R Z1787 u36 36),(R Z6558 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2607,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R (R Z5385 u26 26) u90 90) u107 107),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6920,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5751,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z7192 u28 28),Z2204,Z2204⟩,Z2924⟩,⟨⟨Z512,(R Z4362 u91 91),Z512,Z512⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6174,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R Z2448 u107 107),(R Z7588 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3243⟩,⟨⟨(R u7 Z710 7),Z4887,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6702,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2646,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5401 u26 26) u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2030,Z6979,Z2030,Z2030⟩,Z2846⟩,⟨⟨(R u71 Z362 71),(R (R Z3987 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5800 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z7254 u28 28),Z2295,Z2295⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4598 u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z6330,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2487 108),(R Z7743 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1895,Z6759,Z1895,Z1895⟩,Z2666,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u96 96),(R (R (R Z5321 u26 26) u90 90) u91 91),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,(R u100 Z2704 100)⟩,⟨⟨(R Z270 u22 22),Z3794,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1021 84),(R (R Z5474 u91 91) u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2072,Z7051,Z2072,Z2072⟩,Z2869⟩,⟨⟨(R u65 Z427 65),(R (R Z4285 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,Z5868,Z1353,Z1353⟩,⟨(R u126 Z2384 126),(R Z7360 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z625 u29 29),(R Z4750 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1750 100),Z6502,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2544 121),Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R (R Z5373 u26 26) u90 90) u107 107),Z859,Z859⟩,⟨Z1971,Z6893,Z1971,Z1971⟩,Z2748⟩,⟨⟨(R u7 Z312 7),Z3828,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u86 Z1112 86),Z5715,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2131 u107 107),Z7140,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z2905⟩,⟨⟨(R Z487 u90 90),(R (R Z4311 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6010,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2412,Z7456,Z2412,Z2412⟩,(R u126 Z3200 126)⟩,⟨⟨Z687,Z4857,Z687,Z687⟩,⟨(R u100 Z1792 100),Z6590,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2612,Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),Z6929,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u86 Z2816 86) 126)⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5759 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),Z7199,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2928⟩,⟨⟨Z520,Z4539,Z520,Z520⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z6194 u28 28),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2452 u107 107),(R Z7592 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3254⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6723,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2652,Z3445⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1005 84),(R (R Z5405 u26 26) u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2046,(R Z6996 u28 28),Z2046,Z2046⟩,Z2851⟩,⟨⟨(R u71 Z366 71),Z4046,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1191 32),(R Z5806 u107 107),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7263,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u121 Z2961 121)⟩,⟨⟨Z574,(R Z4611 u107 107),Z574,Z574⟩,⟨Z1706,(R Z6362 u28 28),Z1706,Z1706⟩,⟨Z2495,(R Z7753 u28 28),Z2495,Z2495⟩,Z3317⟩,⟨⟨Z758,(R (R (R Z4950 u14 14) u26 26) u90 90),Z758,Z758⟩,⟨Z1900,(R Z6783 u28 28),Z1900,Z1900⟩,Z2677,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5325 u26 26) u90 90) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6869,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R u86 Z287 86),Z3801,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1046 u22 22),(R Z5483 u91 91),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2076,Z7076,Z2076,Z2076⟩,Z2875⟩,⟨⟨Z436,(R (R Z4291 u26 26) u90 90),Z436,Z436⟩,⟨(R Z1362 u28 28),Z5954,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2391 126),(R Z7413 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1754 100),Z6522,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2551 121),Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5377 u26 26) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1975,Z6898,Z1975,Z1975⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z317 7),Z3833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5723 u107 107),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7153,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z2910⟩,⟨⟨(R Z491 u90 90),(R (R Z4334 u91 91) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u32 Z1558 32),Z6030,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2426,Z7481,Z2426,Z2426⟩,(R u126 Z3205 126)⟩,⟨⟨Z696,(R Z4869 u107 107),Z696,Z696⟩,⟨(R u100 Z1845 100),Z6634,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2623,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R (R Z5393 u26 26) u90 90),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2013 71),Z6940,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2827⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5788,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2280 108),(R Z7217 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4555 u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u1 Z1668 1),(R Z6254 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7600,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z725 7),Z4902,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6739,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2658,Z3469⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3761,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1009 84),(R (R Z5409 u26 26) u90 90),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2055 u36 36),Z7019,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2855⟩,⟨⟨(R u71 Z370 71),(R (R Z4062 u14 14) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u86 Z1212 86),Z5818,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2330,Z7267,Z2330,Z2330⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u108 Z579 108),Z4635,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1730,Z6390,Z1730,Z1730⟩,⟨Z2500,(R Z7761 u28 28),Z2500,Z2500⟩,Z3322⟩,⟨⟨(R u32 Z777 32),(R (R Z5023 u14 14) u107 107),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1908,Z6790,Z1908,Z1908⟩,(R (R Z2692 u20 20) u36 36),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z5365 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6885,Z1954,Z1954⟩,(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨Z291,Z3808,Z291,Z291⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z5494 u91 91),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u57 Z2089 57),Z7081,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2884⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4298 u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u84 Z1440 84),Z5974,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z7441,Z2401,Z2401⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u93 Z641 93),(R (R Z4794 u26 26) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1763,(R Z6538 u28 28),Z1763,Z1763⟩,Z2576,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z5381 u26 26) u90 90),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u7 Z1984 7),(R Z6907 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5741,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u108 Z2166 108),Z7166,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2914⟩,⟨⟨Z499,(R Z4347 u91 91),Z499,Z499⟩,⟨(R Z1579 u29 29),Z6126,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2435,Z7534,Z2435,Z2435⟩,Z3231⟩,⟨⟨(R Z703 u94 94),(R Z4875 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6654,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2640,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5397 u26 26) u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2021 71),(R Z6972 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2834⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5793 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7243,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z548,Z4570,Z548,Z548⟩,⟨(R u65 Z1692 65),Z6298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),Z7704,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4942 u14 14) u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,Z6751,Z1879,Z1879⟩,Z2662,Z3475⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3775,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1013 84),(R (R Z5413 u26 26) u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2059,Z7040,Z2059,Z2059⟩,Z2859⟩,⟨⟨(R u1 Z392 1),(R (R Z4270 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 Z1224 86),Z5835,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2342 u125 125),Z7295,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u108 Z587 108),Z4659,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1736 u36 36),(R Z6410 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2512 57),Z7788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3328⟩,⟨⟨Z788,(R Z5040 u14 14),Z788,Z788⟩,⟨(R Z1920 u69 69),(R Z6839 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u84 Z2696 84),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),Z806,Z806⟩,⟨Z1925,(R Z6847 u28 28),Z1925,Z1925⟩,(R u84 Z2701 84)⟩,⟨⟨Z247,Z3786,Z247,Z247⟩,⟨(R u84 Z1018 84),(R Z5454 u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z2069 100),Z7047,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2865⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5860,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2377 126),Z7340,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u57 Z3030 57)⟩,⟨⟨Z599,Z4727,Z599,Z599⟩,⟨Z1743,Z6486,Z1743,Z1743⟩,(R u121 Z2538 121),Z3341⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5370 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z6890,Z1963,Z1963⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z305 7),Z3825,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u86 Z1105 86),(R Z5508 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2119 121),Z7123,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z477,(R (R Z4306 u26 26) u90 90),Z477,Z477⟩,⟨(R u93 Z1490 93),Z5998,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2407,(R Z7450 u28 28),Z2407,Z2407⟩,(R u108 Z3116 108)⟩,⟨⟨Z682,Z4853,Z682,Z682⟩,⟨(R Z1788 u36 36),(R Z6562 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2608,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R (R Z5386 u26 26) u90 90) u107 107),Z932,Z932⟩,⟨(R u7 Z1993 7),Z6923,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z331 71),Z3862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5752,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z7193,Z2207,Z2207⟩,Z2925⟩,⟨⟨Z514,(R Z4518 u107 107),Z514,Z514⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6182,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2449 u107 107),(R Z7589 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3245⟩,⟨⟨(R u7 Z713 7),Z4888,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6706,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2647,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5402 u26 26) u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2033,Z6981,Z2033,Z2033⟩,Z2847⟩,⟨⟨(R u71 Z363 71),(R Z3990 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5802 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z7255 u28 28),Z2310,Z2310⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4602 u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z6338,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,(R Z7745 u28 28),Z2488,Z2488⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z6761,Z1897,Z1897⟩,Z2667,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u96 96),(R (R (R Z5322 u26 26) u90 90) u91 91),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u84 Z2705 84)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3795,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z1022 84),(R (R Z5476 u91 91) u107 107),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z2073 100),Z7063,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2872⟩,⟨⟨(R u65 Z428 65),(R (R Z4286 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5869,Z1355,Z1355⟩,⟨(R u126 Z2386 126),Z7365,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u57 Z3034 57)⟩,⟨⟨Z626,(R (R (R Z4784 u26 26) u90 90) u91 91),Z626,Z626⟩,⟨(R u100 Z1751 100),Z6506,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2547 121),Z3355⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,(R (R Z5374 u26 26) u90 90),Z864,Z864⟩,⟨Z1972,Z6894,Z1972,Z1972⟩,Z2757⟩,⟨⟨(R u7 Z314 7),Z3829,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u86 Z1114 86),Z5716,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2136,Z7142,Z2136,Z2136⟩,Z2907⟩,⟨⟨Z488,(R Z4327 u91 91),Z488,Z488⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6018,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2413,Z7459,Z2413,Z2413⟩,(R u126 Z3201 126)⟩,⟨⟨Z689,Z4863,Z689,Z689⟩,⟨(R u100 Z1794 100),Z6594,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2613,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z5390 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2007 71),Z6931,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u86 Z2818 86) 126)⟩,⟨⟨(R u7 Z335 7),Z3868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5761,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),Z7200,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2929⟩,⟨⟨(R Z540 u91 91),Z4543,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨(R Z2453 u107 107),(R Z7594 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3255⟩,⟨⟨(R u7 Z720 7),Z4897,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6725,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2655,Z3446⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3758,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1006 84),(R (R Z5406 u26 26) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2050,(R Z6998 u28 28),Z2050,Z2050⟩,Z2852⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4057 u14 14) u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1202 32),(R Z5808 u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7264,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u108 Z576 108),(R Z4619 u107 107),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨(R u108 Z2497 108),(R Z7754 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3318⟩,⟨⟨(R u32 Z764 32),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1902,Z6784,Z1902,Z1902⟩,(R (R Z2689 u20 20) u36 36),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5326 u26 26) u90 90) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z6875,Z1951,Z1951⟩,(R u100 Z2709 100)⟩,⟨⟨Z288,Z3803,Z288,Z288⟩,⟨(R Z1049 u29 29),(R Z5488 u91 91),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2080,Z7077,Z2080,Z2080⟩,Z2876⟩,⟨⟨Z440,(R (R Z4294 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1363 u28 28),Z5958,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),Z7418,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨Z632,(R (R Z4791 u26 26) u90 90),Z632,Z632⟩,⟨Z1755,Z6526,Z1755,Z1755⟩,Z2556,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 (R u84 Z891 84) 86),(R (R Z5378 u26 26) u90 90),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1976,Z6899,Z1976,Z1976⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z319 71),Z3835,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5736,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7158,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z2911⟩,⟨⟨(R Z492 u90 90),(R Z4338 u91 91),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u32 Z1559 32),Z6058,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2427,Z7487,Z2427,Z2427⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z699 u94 94),(R Z4870 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6642,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2632,Z3424⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨(R u84 Z947 84),(R (R Z5394 u26 26) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2016 71),Z6944,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2830⟩,⟨⟨(R u7 Z339 7),Z3882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5789 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2281 108),Z7219,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4559,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1669 1),Z6266,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7615,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z733 71),Z4903,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6743,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2659,Z3470⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3762,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1010 84),(R (R Z5410 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2056 u36 36),Z7024,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2856⟩,⟨⟨Z386,(R (R (R Z4254 u26 26) u90 90) u91 91),Z386,Z386⟩,⟨(R u84 Z1215 84),Z5821,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2332,Z7278,Z2332,Z2332⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u108 Z581 108),Z4639,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1732,Z6394,Z1732,Z1732⟩,⟨Z2504,(R Z7762 u28 28),Z2504,Z2504⟩,Z3323⟩,⟨⟨(R u32 Z778 32),(R Z5030 u14 14),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1911,Z6791,Z1911,Z1911⟩,Z2693,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5366 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,Z6886,Z1955,Z1955⟩,Z2719⟩,⟨⟨(R u86 Z292 86),Z3818,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1056 86),(R Z5496 u91 91),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R u57 Z2095 57),Z7090,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2885⟩,⟨⟨(R Z462 u14 14),(R (R Z4299 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5978,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2402,(R Z7444 u28 28),Z2402,Z2402⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u93 Z644 93),(R (R Z4795 u26 26) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1765,(R Z6542 u28 28),Z1765,Z1765⟩,(R (R Z2581 u54 54) u58 58),Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u7 Z1986 7),Z6909,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z327 71),Z3858,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5744,Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R Z7178 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z2916⟩,⟨⟨Z500,(R Z4350 u91 91),Z500,Z500⟩,⟨(R u93 Z1594 93),(R Z6130 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2437,Z7538,Z2437,Z2437⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z704 u94 94),Z4876,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1850 100),Z6666,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2642,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5398 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2022 71),Z6973,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2836⟩,⟨⟨(R u7 Z343 7),(R (R Z3911 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5794 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7248 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u121 Z2949 121)⟩,⟨⟨Z551,Z4579,Z551,Z551⟩,⟨(R u65 Z1694 65),Z6306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z7713,Z2482,Z2482⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4943 u14 14) u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,(R Z6754 u28 28),Z1885,Z1885⟩,Z2663,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z5414 u26 26) u90 90),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z2061 100),(R Z7043 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2860⟩,⟨⟨(R u1 Z398 1),(R (R Z4271 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),Z5837,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2344 u125 125),Z7301,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u108 Z588 108),Z4663,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1738 u36 36),Z6422,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2516 57),Z7830,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3333⟩,⟨⟨Z795,(R Z5041 u14 14),Z795,Z795⟩,⟨(R Z1921 u69 69),(R Z6841 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2697,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u96 96),(R (R (R Z5319 u26 26) u90 90) u91 91),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1928,Z6851,Z1928,Z1928⟩,(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3789,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1019 84),(R Z5462 u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2070,Z7048,Z2070,Z2070⟩,Z2866⟩,⟨⟨(R u65 Z422 65),(R (R Z4282 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5864,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2380 126),Z7347,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4735 u14 14) u26 26) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1744,(R Z6494 u28 28),Z1744,Z1744⟩,(R u121 Z2541 121),Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5371 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1965,(R Z6891 u28 28),Z1965,Z1965⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z306 7),Z3826,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1106 86),Z5712,(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u121 Z2126 121),(R Z7132 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z479,(R (R Z4307 u26 26) u90 90),Z479,Z479⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6002,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2408,(R Z7451 u28 28),Z2408,Z2408⟩,(R u108 Z3117 108)⟩,⟨⟨Z683,Z4854,Z683,Z683⟩,⟨(R Z1790 u36 36),(R Z6566 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2610,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R (R Z5387 u26 26) u90 90) u107 107),Z935,Z935⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u86 Z2813 86) 126)⟩,⟨⟨(R u71 Z332 71),Z3863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5753 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,Z7195,Z2209,Z2209⟩,Z2926⟩,⟨⟨Z515,Z4523,Z515,Z515⟩,⟨(R u32 Z1614 32),Z6186,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2450 u107 107),(R Z7590 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3246⟩,⟨⟨(R u7 Z714 7),Z4889,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1856 100),Z6710,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2649,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z5403 u26 26) u90 90),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2038,Z6986,Z2038,Z2038⟩,Z2848⟩,⟨⟨(R u71 Z364 71),Z4010,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R Z5804 u107 107),Z1177,Z1177⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7256 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4607 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z6342,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,(R Z7749 u28 28),Z2489,Z2489⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1898,Z6762,Z1898,Z1898⟩,Z2668,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R (R Z5323 u26 26) u90 90) u91 91),Z811,Z811⟩,⟨(R (R Z1948 u46 46) u54 54),Z6861,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u100 Z2706 100)⟩,⟨⟨(R u86 Z285 86),Z3799,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1023,(R (R Z5478 u91 91) u107 107),Z1023,Z1023⟩,⟨(R u100 Z2074 100),(R Z7072 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2873⟩,⟨⟨(R u65 Z430 65),(R (R Z4287 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z7389,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u93 Z628 93),(R (R Z4788 u26 26) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1752 100),Z6510,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2548 121),Z3357⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5375 u26 26) u90 90),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1973,Z6895,Z1973,Z1973⟩,Z2761⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u86 Z1118 86),(R Z5720 u107 107),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2145,Z7146,Z2145,Z2145⟩,Z2908⟩,⟨⟨(R Z489 u90 90),(R Z4330 u91 91),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6022,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2423,Z7460,Z2423,Z2423⟩,(R u126 Z3202 126)⟩,⟨⟨Z691,Z4865,Z691,Z691⟩,⟨(R u100 Z1797 100),Z6618,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2619,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z5391 u26 26) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),Z6934,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2825⟩,⟨⟨(R u7 Z336 7),Z3875,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2215,Z7201,Z2215,Z2215⟩,Z2930⟩,⟨⟨(R Z541 u107 107),Z4551,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u1 Z1663 1),Z6222,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z7595 u28 28),Z2454,Z2454⟩,Z3256⟩,⟨⟨(R u7 Z722 7),Z4899,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1860 100),Z6726,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2656,Z3447⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3759,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),(R (R Z5407 u26 26) u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2052 u36 36),(R Z6999 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2853⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4058 u14 14) u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5816 u107 107),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2323,Z7265,Z2323,Z2323⟩,(R u121 Z2963 121)⟩,⟨⟨Z577,Z4623,Z577,Z577⟩,⟨Z1720,Z6374,Z1720,Z1720⟩,⟨(R u108 Z2498 108),(R Z7756 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3319⟩,⟨⟨(R u32 Z768 32),(R (R Z4960 u14 14) u91 91),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1903,Z6786,Z1903,Z1903⟩,(R (R Z2690 u20 20) u36 36),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z5363 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1952,Z6876,Z1952,Z1952⟩,(R u84 Z2710 84)⟩,⟨⟨(R u86 Z289 86),Z3805,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z5489 u91 91),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨Z2083,Z7079,Z2083,Z2083⟩,Z2877⟩,⟨⟨Z444,(R (R Z4295 u26 26) u90 90),Z444,Z444⟩,⟨(R Z1364 u28 28),Z5962,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2394 126),(R Z7434 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3071⟩,⟨⟨(R u93 Z635 93),(R (R Z4792 u26 26) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1756,Z6530,Z1756,Z1756⟩,Z2560,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R (R Z5379 u26 26) u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1977,Z6900,Z1977,Z1977⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z320 71),Z3837,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5738,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7164,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2912⟩,⟨⟨Z493,(R Z4342 u91 91),Z493,Z493⟩,⟨(R u32 Z1560 32),(R Z6062 u28 28),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2430,Z7488,Z2430,Z2430⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z701 u94 94),(R Z4871 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1847 100),Z6646,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2634,Z3425⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u84 Z950 84),(R (R Z5395 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2018 71),(R Z6961 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2831⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5790 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7225,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u57 Z2945 57)⟩,⟨⟨Z546,Z4562,Z546,Z546⟩,⟨(R u1 Z1672 1),Z6282,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7630,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4937 u14 14) u26 26) u90 90) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1867 100),Z6745,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2660,Z3471⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3763,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1011 84),(R (R Z5411 u26 26) u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z2057 100),Z7026,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2857⟩,⟨⟨Z387,(R (R (R Z4255 u26 26) u90 90) u91 91),Z387,Z387⟩,⟨(R u86 (R u84 Z1220 84) 86),Z5825,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z2334,Z7284,Z2334,Z2334⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u108 Z582 108),Z4647,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1734 u36 36),Z6398,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,(R Z7766 u28 28),Z2507,Z2507⟩,Z3326⟩,⟨⟨(R Z780 u14 14),(R Z5031 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1914,(R Z6808 u28 28),Z1914,Z1914⟩,Z2694,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5367 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z6887,Z1957,Z1957⟩,Z2735⟩,⟨⟨(R u86 Z293 86),Z3821,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z5498 u91 91),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R u57 Z2099 57),(R Z7097 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2888⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z4302 u26 26) u90 90),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u93 Z1484 93),Z5986,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2404,(R Z7445 u28 28),Z2404,Z2404⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),(R (R Z4796 u26 26) u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1779,(R Z6546 u28 28),Z1779,Z1779⟩,(R (R Z2582 u54 54) u58 58),Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1987 7),Z6911,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5745,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),Z7189,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2920⟩,⟨⟨Z503,(R Z4355 u91 91),Z503,Z503⟩,⟨(R u93 Z1595 93),Z6158,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2441,(R Z7568 u28 28),Z2441,Z2441⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z705,Z4881,Z705,Z705⟩,⟨(R u100 Z1851 100),Z6682,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2644,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5399 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),Z6976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2837⟩,⟨⟨(R u7 Z344 7),(R (R Z3985 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5796 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7250 u28 28),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u121 Z2951 121)⟩,⟨⟨Z557,(R Z4594 u107 107),Z557,Z557⟩,⟨(R u65 Z1695 65),(R Z6310 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2485 108),Z7724,(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z6755,Z1893,Z1893⟩,Z2664,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5415 u26 26) u90 90),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2062 100),Z7044,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2862⟩,⟨⟨(R u1 Z402 1),(R (R Z4274 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5841,Z1235,Z1235⟩,⟨(R Z2345 u125 125),(R Z7322 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u108 Z590 108),Z4671,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u100 Z1739 100),Z6438,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2518 57),Z7831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3335⟩,⟨⟨Z797,(R Z5042 u14 14),Z797,Z797⟩,⟨(R Z1922 u69 69),(R Z6843 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u100 Z2698 100),Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36716 ok36716)
