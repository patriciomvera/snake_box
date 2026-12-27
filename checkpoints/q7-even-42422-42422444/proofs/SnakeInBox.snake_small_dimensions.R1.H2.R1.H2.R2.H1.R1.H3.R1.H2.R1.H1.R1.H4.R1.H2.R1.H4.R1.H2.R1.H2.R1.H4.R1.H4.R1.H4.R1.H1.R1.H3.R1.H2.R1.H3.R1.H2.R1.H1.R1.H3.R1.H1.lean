import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s42992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 6494001601647080685604) (lf 90117)) (node (lf 6510092321) (lf 963886874261880872) (lf 6510092321) (lf 6510092321)) (node (lf 15235375299) (lf 112158239965260) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 1103496269055787046) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 100064887291958) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 8043744281021662281772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 123153759010912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 1103490773510832196) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 9060728938) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 98964503085108) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 6272631650169745866760) (lf 3293467) (lf 3293467))) (node (node (lf 5972860937) (lf 981870487788011548) (lf 5972860937) (lf 5972860937)) (node (lf 66524279119913) (lf 117656200593466) (lf 66524279119913) (lf 66524279119913)) (node (lf 123159866687700) (lf 1130500273828397082) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211591) (lf 7010456383720266088468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 981870490002604060) (lf 7969822193439333613606) (lf 1204359)) (node (lf 15235113123) (lf 123152416636968) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 116555346903124) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 1130517867088445482) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552868493) (lf 105561169854475) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 94566053888044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1103466580228128776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735103) (lf 1103503967784779846) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013756563) (lf 6641602571436743295004) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 918834386387435574) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522516036) (lf 1103475377126588436) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260711) (lf 5682263784414951669772) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 864785690750451752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8456585274) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 138001057775648) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293521) (lf 6789149498030877360148) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483134469) (lf 9328951336) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8043591158634331406380) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 1008923971121053782) (lf 1777863) (lf 1777863)) (node (lf 15906513073) (lf 1130517867491098672) (lf 15906513073) (lf 15906513073))) (node (node (lf 647215) (lf 1008923970718318603) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8265006135112823734324) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1103489669972656136) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 1130534363252768862) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 8043600157037493141532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1008906379203444790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1103503964429336596) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244337) (lf 6124994649384040972300) (lf 3244337) (lf 3244337))) (node (node (lf 1279038238836817932) (lf 1008905279020367912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691372703) (lf 981890280339488832) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 1103483074781839396) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490139) (lf 7231862349700968775702) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 864790088797028359) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 8265006130714777223212) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829040083011) (lf 119854821310554) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023651) (lf 1130522266074546232) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 123154363039840) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941189365801) (lf 963869283015376948) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573325) (lf 1130485979237498892) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326221) (lf 7674521149379438624776) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 864776898415689756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 105559827677242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1103489670912180246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391803) (lf 6789149493632830849036) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 8053538856) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 954875279644983372) (lf 12953567408) (lf 12953567408)) (node (lf 15101313240) (lf 1103512761596231716) (lf 15101313240) (lf 15101313240)) (node (lf 3391851) (lf 7453250302382673575962) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 6789194542823244169252) (lf 286731)) (node (lf 2885984291) (lf 116556286296104) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 963886875201421396) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400238163494748198) (lf 1103503965637296166) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 9060532282) (lf 1400971) (lf 1400971)) (node (lf 95668988559498) (lf 963864886713696300) (lf 95668988559498) (lf 95668988559498)) (node (lf 42336231399437) (lf 8456585316) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 1103496271069052996) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 9060728952) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 981884780365168694) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 3490077) (lf 7305649318299359805448) (lf 3490077) (lf 3490077))) (node (node (lf 5973155873) (lf 1008892086491807772) (lf 5973155873) (lf 5973155873)) (node (lf 8120705081) (lf 119854821228602) (lf 8120705081) (lf 8120705081)) (node (lf 1558297154224275530) (lf 1130512368456482842) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342663) (lf 828743699054985236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 85771235967004) (lf 7453313361573549899818) (lf 1335435)) (node (lf 55528357437477) (lf 7114358824) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736550504384708614) (lf 116556286443604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826438291503) (lf 1103512761998884906) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6346382602072256233604) (lf 105561572507659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 7084369478396991160372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 1103472077786349576) (lf 5436465223) (lf 5436465223)) (node (lf 1040505) (lf 1103500669518282826) (lf 1040505) (lf 1040505))) (node (node (lf 3557007381) (lf 7895981168451274506268) (lf 3557007381) (lf 3557007381)) (node (lf 1098979476296319140) (lf 7896161326730020814902) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307530437) (lf 1103483073708097556) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 981879282806915112) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 918839885153534016) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 138002265882656) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424597) (lf 7969822183543728963604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 9329115176) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 8264961094718503436332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027366537) (lf 117655798054998) (lf 14027366537) (lf 14027366537)) (node (lf 974931) (lf 1130525564072607792) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 1008926172627337306) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 864790092957876276) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1103492968507588616) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248516) (lf 864776894657544220) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091735) (lf 100063612010550) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 134700240994326) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375413) (lf 8191029985643268849676) (lf 3375413) (lf 3375413))) (node (node (lf 10537353356) (lf 864791188308672552) (lf 10537353356) (lf 10537353356)) (node (lf 864796144030826654) (lf 1008911878103760960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 7010591492808599076886) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 98964099989515) (lf 1122439) (lf 1122439)) (node (lf 31338833158153) (lf 864785694508711980) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 119855223980122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 8053882891) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 981883681524891700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206735) (lf 1103472078054785036) (lf 15101206735) (lf 15101206735)) (node (lf 3260687) (lf 6789095448238279049224) (lf 3260687) (lf 3260687))) (node (node (lf 1543675913) (lf 918820092736274460) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 105561572507706) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 1103496267982045206) (lf 5973401685) (lf 5973401685)) (node (lf 3522875) (lf 7231952416195958210572) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 963875879145439272) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 963882478899740748) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1103478676869480486) (lf 1859683) (lf 1859683)) (node (lf 3285391) (lf 792723697592205344) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 6789167522324991524902) (lf 548899)) (node (lf 11208532131) (lf 117655797940264) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565911115702276) (lf 963886876946251860) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1630363545429098570) (lf 1103478677137915946) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 9329000506) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 981879285223211052) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8456700006) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577642678) (lf 1130525565414785092) (lf 16577642678) (lf 16577642678))) (node (node (lf 5570256915) (lf 810733698323644444) (lf 5570256915) (lf 5570256915)) (node (lf 12282388643) (lf 100063611666486) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 1103466581033435156) (lf 14430134467) (lf 14430134467)) (node (lf 3277089) (lf 6789194527430081380360) (lf 3277089) (lf 3277089))) (node (node (lf 50029859676187) (lf 85769960849436) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565532897460) (lf 123153758814266) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610245066907) (lf 1130525562596212762) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260747) (lf 6125057704176870785044) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 94560953106439) (lf 8191264189316566958122) (lf 1597603)) (node (lf 99517413499043) (lf 8053899304) (lf 99517413499043) (lf 99517413499043)) (node (lf 963883583311200390) (lf 116556689244244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040706222) (lf 1103486374122078256) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046286980775231620) (lf 112158239719435) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 819754096281436212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 991297) (lf 1130534361910591562) (lf 991297) (lf 991297))) (node (node (lf 99516339626131) (lf 774704906270769180) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 963870382527004726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098995421161226388) (lf 1103489670777962516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 981870491076804746) (lf 94566053412904) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576148511) (lf 954868682172563520) (lf 34638576148511) (lf 34638576148511)) (node (lf 105785658228184424664121374) (lf 138003608223776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359063) (lf 792716001010778134) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 94567328596012) (lf 13221568645) (lf 13221568645)) (node (lf 95668720124038) (lf 864785690750566444) (lf 95668720124038) (lf 95668720124038)) (node (lf 1777873) (lf 117655798104150) (lf 1777873) (lf 1777873)) (node (lf 679987) (lf 1130507972423172152) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 119853881704455) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 8265096207105371308084) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103500665089097736) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 6493920521460625080328) (lf 3211529) (lf 3211529))) (node (node (lf 5838725143) (lf 85769020981276) (lf 5838725143) (lf 5838725143)) (node (lf 105015642841239) (lf 100064014680118) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1103473178237517846) (lf 122609976631495) (lf 122609976631495)) (node (lf 3506485) (lf 7010456379322219577356) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 100062269456424) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 105560230641728) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 1103492970386636836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424613) (lf 765696601867157530) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 100064886734902) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 918828890439909420) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 123152416669792) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 1130512370872401982) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 9060679782) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 1008905279289163828) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 1130496974353940492) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277079) (lf 792708304429383688) (lf 3277079) (lf 3277079))) (node (node (lf 3825475607) (lf 954848889621086236) (lf 3825475607) (lf 3825475607)) (node (lf 66524816023607) (lf 112158239719482) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 1103503964563554326) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309887) (lf 8191264172823892541452) (lf 3309887) (lf 3309887))) (node (node (lf 999903581552459926) (lf 105560230330408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13356277955) (lf 1008918473428697164) (lf 13356277955) (lf 13356277955)) (node (lf 15235301538) (lf 1103486373450989606) (lf 15235301538) (lf 15235301538)) (node (lf 3391859) (lf 972867685371379744) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 7231952430489609371686) (lf 1204357)) (node (lf 11476983971) (lf 119853881704488) (lf 11476983971) (lf 11476983971)) (node (lf 14295867589) (lf 981901275455766612) (lf 14295867589) (lf 14295867589)) (node (lf 1941677) (lf 1130507971483648042) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017453136398098442) (lf 9060728890) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 1008900882987483180) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1103463281693196296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 1103496271203270726) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 1008892084880736284) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869924) (lf 864791190858891318) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8043744303020015894674) (lf 1103472078591655956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178789) (lf 7969822176946659196936) (lf 3178789) (lf 3178789))) (node (node (lf 50029859659795) (lf 85769960898588) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576115739) (lf 7114375226) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967331803290) (lf 137999849668640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490125) (lf 7305649324896429572116) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 100064886702120) (lf 7674755362948341383224) (lf 1409359877)) (node (lf 94569074278532) (lf 8456699944) (lf 94569074278532) (lf 94569074278532)) (node (lf 13356277897) (lf 981902373625217110) (lf 13356277897) (lf 13356277897)) (node (lf 1958065) (lf 1130512369932877872) (lf 1958065) (lf 1958065))) (node (node (lf 647185) (lf 116556286296075) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 98964502691892) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1103483072902791176) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 1130534362313244752) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 810733701947621404) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 981884781170737206) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 1103496267847827476) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 7969660049559096819724) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 918833285130780712) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608856825886) (lf 8265123235300205346880) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195727) (lf 1103475378200330276) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359067) (lf 999881586956828694) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 94566053412875) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 94566053527596) (lf 26940786663461) (lf 26940786663461)) (node (lf 972891882010476680) (lf 1008926170144309338) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2007267) (lf 1130514569493037112) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 119855828156506) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 954862085102796852) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1103512759717183496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178765) (lf 675614713043927048) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 7896071240443822080028) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 918839882200645690) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1130500273559961622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424567) (lf 855760899175350284) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 119852807700520) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 105561572851776) (lf 4362477601) (lf 4362477601)) (node (lf 6510288977) (lf 1103500666968145956) (lf 6510288977) (lf 6510288977)) (node (lf 3359079) (lf 6493992588950267789338) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79174032212100) (lf 100064618692662) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 954857685714108460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 123153356210272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 1103500668712976446) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 8456552459) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 98964503035956) (lf 12953460909) (lf 12953460909)) (node (lf 1712273) (lf 1130504670935449612) (lf 1712273) (lf 1712273)) (node (lf 3162395) (lf 936823494652723208) (lf 3162395) (lf 3162395))) (node (node (lf 2214764553) (lf 954848891365916700) (lf 2214764553) (lf 2214764553)) (node (lf 35737953542185) (lf 116556688949306) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 137999044313114) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195205) (lf 6789077440436839301140) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777233) (lf 1008918473160097832) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 112158239916108) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1103490771497566246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539315) (lf 882796790993436704) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 6789149506826970382372) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1008922871206674472) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 112158642618444) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130517866820010022) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 105557411708939) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8265105209906579554348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 8053899364) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 1130512371275055172) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 8456585227) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 98964503199796) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 1103492968776024076) (lf 5704933395) (lf 5704933395)) (node (lf 3375389) (lf 6493992579054663139336) (lf 3375389) (lf 3375389))) (node (node (lf 5973155861) (lf 981870488727535644) (lf 5973155861) (lf 5973155861)) (node (lf 8120639541) (lf 1008926169741606970) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1130504671874973722) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 738671705165398036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 85771235917852) (lf 8191183122324250886182) (lf 1335431)) (node (lf 1351717) (lf 123153356161064) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 116556286427220) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324303) (lf 1103500667370799146) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 105562445381696) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 94566053920812) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027648652) (lf 1130488177992351752) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523604031) (lf 1130525565549002822) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161240211) (lf 774704901707366428) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 918834386655871030) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522515988) (lf 1130496974890811412) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3309863) (lf 666609712812425228) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 918828887084204072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 8456699962) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 138001460477984) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342673) (lf 7453232284685629177876) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 6845431819) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 8264952087519248678956) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630345) (lf 1008923971389489238) (lf 1630345) (lf 1630345)) (node (lf 1712305) (lf 1103500667773452336) (lf 1712305) (lf 1712305))) (node (node (lf 81605370723245044590002182) (lf 117656804851798) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 864790091213045812) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1130511267736879112) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 954862087519248530) (lf 819740901202378780) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104703966975552176150) (lf 1008906380142968886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 1130525562193559572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260721) (lf 6789077436038792790028) (lf 3260721) (lf 3260721))) (node (node (lf 1279039888305586188) (lf 98964099989544) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935550638) (lf 1008911876358930496) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245099679) (lf 1130504672546062372) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539291) (lf 6272640665065582018582) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 188423) (lf 188423)) (node (lf 31338833174537) (lf 864785693166534700) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 119855223963738) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1103503966845255736) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 123154631475296) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 963869284357554228) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448525) (lf 1103466580496564236) (lf 14027448525) (lf 14027448525)) (node (lf 3162383) (lf 7969669054559328321544) (lf 3162383) (lf 3162383))) (node (node (lf 963870386419851398) (lf 864776898818342940) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 105559961894970) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1130512368188047382) (lf 1777753) (lf 1777753)) (node (lf 3440955) (lf 6789167508031340363788) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 8456192040) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 8265105227498765598796) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313232) (lf 1130534359360454692) (lf 15101313232) (lf 15101313232)) (node (lf 3441003) (lf 8191183115727181119514) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 7674638258362913259556) (lf 548875)) (node (lf 2886000675) (lf 116556688949288) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 963886875335639124) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076801099) (lf 1130525563401519142) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1663115) (lf 9328967738) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 981879283612598316) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8456700004) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 1130517868833275972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 8456699915) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 100062269489206) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 3522845) (lf 8781388844198808289288) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028832359645192) (lf 1008892086894460956) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8120639529) (lf 119855223881786) (lf 8120639529) (lf 8120639529)) (node (lf 1558297154224275482) (lf 1130514567479771162) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162443) (lf 855765297221861396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 85771236081692) (lf 7674674290458467172394) (lf 1597579)) (node (lf 55528894308389) (lf 8053882920) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504854511622) (lf 116556689096788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13503516619794991923246) (lf 1130534359763107882) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 112159514984524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 7527091336166825705524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 1130493675550572552) (lf 6376005711) (lf 6376005711)) (node (lf 1040481) (lf 1130522267282505802) (lf 1040481) (lf 1040481))) (node (node (lf 5704491029) (lf 8043555121041219354652) (lf 5704491029) (lf 5704491029)) (node (lf 1098979476296319124) (lf 954863183674900534) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307415701) (lf 1130504671472320532) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 1008900880973791272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956091) (lf 918839885556187200) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 138002668584992) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473749) (lf 6051225692985136201750) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 9060728872) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 819749697295401004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777861) (lf 117656200708182) (lf 1777861) (lf 1777861)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 119856096378970) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 918833288083767348) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 666607513789169672) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 918820090991296540) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 100064014663734) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 137998775877654) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391797) (lf 6051225687487578062860) (lf 3391797) (lf 3391797))) (node (node (lf 86321998758028) (lf 918834384642424872) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015575691422) (lf 105560230625344) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 1130511269615927332) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 7969822184643240591382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 98965107228724) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 864785694911365164) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 119854821359706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1103489673596534846) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 9329115236) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 981883681659109428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 1130493675819008012) (lf 15101206733) (lf 15101206733)) (node (lf 3293455) (lf 7010456377123196321800) (lf 3293455) (lf 3293455))) (node (node (lf 3825393685) (lf 918820093004709916) (lf 3825393685) (lf 3825393685)) (node (lf 66524279136309) (lf 981896874993221690) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 1130517865746268182) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211583) (lf 7453313345080875483148) (lf 3211583) (lf 3211583))) (node (node (lf 12819095703) (lf 981890277923356712) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 981896876067078220) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1130500274633703462) (lf 6913040483) (lf 6913040483)) (node (lf 3309935) (lf 882795691481792544) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235426332) (lf 7453250308979743342630) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 117656200593448) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 981901273710936148) (lf 13758931139) (lf 13758931139)) (node (lf 1630363545429098538) (lf 1130500274902138922) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 9060679738) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1008900881242652716) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8456700010) (lf 114912724082829) (lf 114912724082829)) (node (lf 8120901689) (lf 1103512763743715396) (lf 8120901689) (lf 8120901689))) (node (node (lf 10134659219) (lf 819740897712603164) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 100064014319670) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130488178797658132) (lf 14430134419) (lf 14430134419)) (node (lf 3293473) (lf 7010555456314998652936) (lf 3293473) (lf 3293473))) (node (node (lf 32437539397651) (lf 85770363502620) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416630964) (lf 7114358842) (lf 12416630964) (lf 12416630964)) (node (lf 122610245001371) (lf 1130534358689366042) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342667) (lf 6493992585651732906004) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 94567060045864) (lf 7453367412465659838520) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 8456552488) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382981) (lf 8265123247394833252438) (lf 14027382981) (lf 14027382981)) (node (lf 1958125) (lf 1130507971886301232) (lf 1958125) (lf 1958125))) (node (node (lf 139271) (lf 112159246762060) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 819754096684089396) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1130496974085505032) (lf 7449731147) (lf 7449731147)) (node (lf 794689) (lf 1103500669920936016) (lf 794689) (lf 794689))) (node (node (lf 117108525670547) (lf 7084360458003596869660) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 963870382929657910) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 1103490770289606676) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3375405) (lf 7305577262904345001996) (lf 3375405) (lf 3375405))) (node (node (lf 981871590588432522) (lf 94566456066088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705591) (lf 954868682575216704) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 138004682096672) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408215) (lf 828744798566613014) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 864785690750451719) (lf 10000375941) (lf 10000375941)) (node (lf 100066766635142) (lf 981879282807029804) (lf 100066766635142) (lf 100066766635142)) (node (lf 14564335753) (lf 117656200757334) (lf 14564335753) (lf 14564335753)) (node (lf 1666396739890462770) (lf 1103489673193881656) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695883) (lf 119856096428122) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 954862083760619572) (lf 12819226795) (lf 12819226795)) (node (lf 1513262256791076940) (lf 1130522262853320712) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 3227913) (lf 6789068426640514777096) (lf 3227913) (lf 3227913))) (node (node (lf 5838921751) (lf 85769960505372) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 100063612059702) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522869) (lf 7453178237092054122508) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 100063611633704) (lf 2214846487) (lf 2214846487)) (node (lf 4362592305) (lf 105561170165824) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018337) (lf 1130514568150859812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457381) (lf 792718200034033690) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2751537157) (lf 864791188308672523) (lf 2751537157) (lf 2751537157)) (node (lf 58827831894059) (lf 7896161321232462676012) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 123153356193888) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 8053899275) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1008905280631341108) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1103478675124649996) (lf 14027432081) (lf 14027432081)) (node (lf 3293463) (lf 828737101985218568) (lf 3293463) (lf 3293463))) (node (node (lf 5972959255) (lf 954848889755303964) (lf 5972959255) (lf 5972959255)) (node (lf 3825655849) (lf 112158642372666) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 1130525562327777302) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 675621310113693716) (lf 3350935) (lf 3350935))) (node (node (lf 2214846493) (lf 105561169854504) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 1008918473831350348) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 1130507971215212582) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424627) (lf 999889283538255904) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 85771235573788) (lf 7305739406784581795878) (lf 1335429)) (node (lf 12013854883) (lf 119854821228584) (lf 12013854883) (lf 12013854883)) (node (lf 13758931077) (lf 1008922871475208276) (lf 13758931077) (lf 13758931077)) (node (lf 15906480301) (lf 1130511270018580522) (lf 15906480301) (lf 15906480301))) (node (node (lf 86321394720901) (lf 9329164346) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 94566053871660) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1130484879457419272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 1130517868967493702) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 85769020833820) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869908) (lf 864791191127326774) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 8781505937789120135176) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 85770363551772) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 8053899322) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 138000118136864) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178833) (lf 7969732111551181389844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 112159514787880) (lf 7969903268128231079992) (lf 2483101701)) (node (lf 98967120789636) (lf 7084360466799689891884) (lf 98967120789636) (lf 98967120789636)) (node (lf 14564335815) (lf 981902374564741206) (lf 14564335815) (lf 14564335815)) (node (lf 16040730801) (lf 1103492971191943216) (lf 16040730801) (lf 16040730801))) (node (node (lf 253959) (lf 116557561659476) (lf 253959) (lf 253959)) (node (lf 7449485359) (lf 7527136372163099492404) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1130504670667014152) (lf 14027448523) (lf 14027448523)) (node (lf 3219847) (lf 1103503968992739416) (lf 3219847) (lf 3219847))) (node (node (lf 117110136348821) (lf 810733702887145500) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 981884781439172662) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1130517865612050452) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522861) (lf 8191020978444014092300) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 954862082686615592) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 981890278728876096) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 1130496975964553252) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391835) (lf 6125057705276382412822) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 94567329103916) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 94566456180780) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1008926170412744794) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1103496270263746616) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 119856096591962) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 954862085505450036) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791076880) (lf 1130534357481406472) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3195149) (lf 6051207670890045292552) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 8043645193033766928412) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 963875879145439290) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1103483073842315286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3506487) (lf 6125057699778824273932) (lf 3506487) (lf 3506487))) (node (node (lf 4228112411) (lf 123151745237032) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 105561572966464) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 1130522264732368932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408231) (lf 7010501423015074758682) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 100064887128118) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 954857685848326188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 123153758863456) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 1130522266477199422) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 8053932043) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 98964100399156) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1130507969470382092) (lf 15101206673) (lf 15101206673)) (node (lf 3195163) (lf 972852292208558088) (lf 3195163) (lf 3195163))) (node (node (lf 3825475605) (lf 963856090218020892) (lf 3825475605) (lf 3825475605)) (node (lf 4362543157) (lf 981902372551442490) (lf 4362543157) (lf 4362543157)) (node (lf 14564384981) (lf 1130493676758532122) (lf 14564384981) (lf 14564384981)) (node (lf 3227973) (lf 7674521155976508391444) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293661) (lf 112157300195368) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 112158642569292) (lf 14161600707) (lf 14161600707)) (node (lf 195719848296484) (lf 1130512369261789222) (lf 195719848296484) (lf 195719848296484)) (node (lf 3252619) (lf 882802288551657504) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 7969741127546529169444) (lf 286725)) (node (lf 1335331) (lf 116555078336552) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 112158642733132) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219142) (lf 1103500667102363686) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 119855827861562) (lf 1155211) (lf 1155211)) (node (lf 95669055742090) (lf 963864884968865836) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921925) (lf 8456552548) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 1103492972534120516) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845489248239752) (lf 9329164394) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959857203) (lf 864791188308705334) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1130514566540247052) (lf 6107619411) (lf 6107619411)) (node (lf 3391773) (lf 6789140484234552836104) (lf 3391773) (lf 3391773))) (node (node (lf 3825475593) (lf 981870489130188828) (lf 3825475593) (lf 3825475593)) (node (lf 4362543145) (lf 119853613269050) (lf 4362543145) (lf 4362543145)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260743) (lf 765693303332274196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 85771235934236) (lf 8781478932684030279718) (lf 1597575)) (node (lf 55528088969251) (lf 123153758814248) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027664488512300269574) (lf 116556689080404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438324271) (lf 1130522265135022122) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 105561572507655) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 94566456573996) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 134699301470216) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 1130534361642156102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 7084324429206577840156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 918834387595395126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1103478675661520916) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326247) (lf 6051198665889813790732) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 954857684640038952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8265060184905422045248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 138001863180320) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375445) (lf 7305739396888977145876) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 9329000488) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 810742498980167724) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335813) (lf 1008923972329013334) (lf 14564335813) (lf 14564335813)) (node (lf 130857723101360) (lf 1130522265537675312) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1187979) (lf 117657073287254) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 864790091615698996) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1103490769484300296) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 5682227753418909384712) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 819740902141902876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091763) (lf 1008906380545622070) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511405016791359471638) (lf 1130534358286712852) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309873) (lf 7010438364923710062604) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 98964502642728) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550622) (lf 1008911876761583680) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973774) (lf 1103486373316771876) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162463) (lf 6789149499130388987926) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 981883684142137396) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 864785693300752428) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829979639883) (lf 119853881802842) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 1130525564609478712) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 9329000548) (lf 1140957193) (lf 1140957193)) (node (lf 26941055115281) (lf 963869284760207412) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206735) (lf 1130488178260787212) (lf 15101206735) (lf 15101206735)) (node (lf 3211535) (lf 693629111553441800) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551422750854) (lf 8043699236229295472668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 105560230330426) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1103492969447112726) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473723) (lf 7453250294686092181516) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 918839882200645672) (lf 10671579287) (lf 10671579287)) (node (lf 12953518256) (lf 963882477557563468) (lf 12953518256) (lf 12953518256)) (node (lf 123709958062288) (lf 1103475378334548006) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457387) (lf 747687700647411744) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 7231952429390097743908) (lf 286739)) (node (lf 6644097059) (lf 1008923970718318632) (lf 6644097059) (lf 6644097059)) (node (lf 11953940561512599404548) (lf 963886875604074580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61030076604459) (lf 1103512761730449446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 7114014727) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 981879283881033772) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 8053932134) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986667575) (lf 1103500669115629636) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 9329164408) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 100062403706934) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 6494001586253917896712) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 85768752889884) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 123152013983802) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 1130517866014703642) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195211) (lf 936830091722489876) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 85770967695388) (lf 7969822195638356869162) (lf 1335443)) (node (lf 55528894341157) (lf 8456536104) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 116556286476372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538449985582) (lf 1103483075587145776) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7527046280383705464964) (lf 112159515033676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 7896026217641687826484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 1103473177297993736) (lf 7449747535) (lf 7449747535)) (node (lf 1040449) (lf 1130525565817438282) (lf 1040449) (lf 1040449))) (node (node (lf 5704687637) (lf 8264916049926136627228) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 954863184614424630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070630109380) (lf 1103486372243030036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244331) (lf 6789068428839538032652) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 94564845453352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 7896161332227578953792) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 134704670638112) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490133) (lf 6789095455934860443670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 8456044555) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 819749698234925100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 117655798071382) (lf 14564237449) (lf 14564237449)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 119855827959898) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 918833288486420532) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1103496267042521096) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 6051198663690790535176) (lf 3383707) (lf 3383707))) (node (node (lf 5838659603) (lf 981870486714007580) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 100062672502838) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1103472078725873686) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424565) (lf 6125012663782550487052) (lf 3424565) (lf 3424565))) (node (node (lf 10537304204) (lf 963870381587218472) (lf 10537304204) (lf 10537304204)) (node (lf 1581121) (lf 105561170149440) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 1103490771363348516) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375461) (lf 8191327228716233981974) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 98964502642699) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 8043699245025388494892) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99740291233317385855918090) (lf 119855224012890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 9060728932) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681310224) (lf 981883682867068980) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1712333) (lf 1130494775330652172) (lf 1712333) (lf 1712333)) (node (lf 3326223) (lf 738665108095631368) (lf 3326223) (lf 3326223))) (node (node (lf 5972877333) (lf 918820093944234012) (lf 5972877333) (lf 5972877333)) (node (lf 35737953558569) (lf 112157031759930) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 1103500666028621846) (lf 6510288983) (lf 6510288983)) (node (lf 3244351) (lf 7674674273965792755724) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 1008911876090232872) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 981896877006602316) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1103483074916057126) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 891802890870751264) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 774704907143184412) (lf 6789194543922755797030) (lf 1106053)) (node (lf 12013838499) (lf 1008926169741606952) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 981901274113589332) (lf 14295802051) (lf 14295802051)) (node (lf 1630361895557480490) (lf 1103483075184492586) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 8053538827) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 1008900881376870444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 1103458883646619656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264353848) (lf 1130534361507938372) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10403094675) (lf 85765799608348) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8043645207327418089526) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 134700106776596) (lf 14698569923) (lf 14698569923)) (node (lf 3326241) (lf 8781442887394336833544) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 85769021341724) (lf 50029725442067) (lf 50029725442067)) (node (lf 12886417590) (lf 8053882938) (lf 12886417590) (lf 12886417590)) (node (lf 1126021967331868874) (lf 134701180551200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375437) (lf 6789140490831622602772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 94560953106443) (lf 7674728341350577111096) (lf 1089541)) (node (lf 810742502000967812) (lf 8053932072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564253893) (lf 981902373222563926) (lf 14564253893) (lf 14564253893)) (node (lf 16040960177) (lf 1103489672657010736) (lf 16040960177) (lf 16040960177))) (node (node (lf 253969) (lf 112159515197516) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 98963160514612) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1103478674856214536) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 1103503968455868496) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283283) (lf 810733701544968220) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 963870383869182006) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 3391789) (lf 7453151215494289850380) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 819754091852234792) (lf 1286173) (lf 1286173)) (node (lf 69823216705583) (lf 8265105220901695832128) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658223678075989245982) (lf 1103473179177041956) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424599) (lf 936831191234117654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 981879282806915079) (lf 11074117765) (lf 11074117765)) (node (lf 100067236438150) (lf 1008900880973905964) (lf 100067236438150) (lf 100067236438150)) (node (lf 1712265) (lf 117656200872022) (lf 1712265) (lf 1712265)) (node (lf 2023669) (lf 1103490772705525816) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 119854821228551) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 954862083894837300) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 1103503963624030216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293449) (lf 7674512142180183867400) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 85770363158556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 100064014712886) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 1130496975025029142) (lf 122609976533143) (lf 122609976533143)) (node (lf 3359031) (lf 8191048000041778364428) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 100064014286888) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 105561572819008) (lf 4362592289) (lf 4362592289)) (node (lf 6510338129) (lf 1103496268921569316) (lf 6510338129) (lf 6510338129)) (node (lf 3506533) (lf 855768595756744730) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2751602697) (lf 918834388870463542) (lf 2751602697) (lf 2751602697)) (node (lf 58827831861283) (lf 8043735273822407524396) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416439491) (lf 123153758847072) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007253) (lf 1103496270666399806) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 9329115238) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 1008905281033994292) (lf 12953460911) (lf 12953460911)) (node (lf 1843409) (lf 1130500272888872972) (lf 1843409) (lf 1843409)) (node (lf 3326231) (lf 882780298318970888) (lf 3326231) (lf 3326231))) (node (node (lf 3825393673) (lf 954848890023739420) (lf 3825393673) (lf 3825393673)) (node (lf 66524279136297) (lf 116554944118842) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 1130534358420930582) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 105561572507688) (lf 4362346525) (lf 4362346525)) (node (lf 14161584323) (lf 1008918474770874444) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1103489671985922086) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473779) (lf 792724797103849504) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597573) (lf 864776894657298439) (lf 7453313359374526644262) (lf 1597573)) (node (lf 15235080355) (lf 119855223881768) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 1008922872817385556) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 1130512369530224682) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 981890281211904064) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 94566456524844) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1103464381204840456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16779215084) (lf 1103500669249847366) (lf 16779215084) (lf 16779215084))) (node (node (lf 12013723795) (lf 85769960357916) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 864791192066850870) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972369477) (lf 1103473178103300116) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211559) (lf 8191327221019652587528) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 85770363666460) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 8456552506) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 138000520839200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211601) (lf 8781388850795878055956) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 119856096297000) (lf 8191327247407931654200) (lf 4630585349)) (node (lf 810742502000967812) (lf 7822230229749414133804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 981902374967394390) (lf 1712327) (lf 1712327)) (node (lf 1941713) (lf 1130514568956166192) (lf 1941713) (lf 1941713))) (node (node (lf 385055) (lf 116557293273172) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 7822284277342989189172) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1103486371437723656) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 1103512765085892696) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 810733703289798684) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161703) (lf 981884782378696758) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 1103500665894404116) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178801) (lf 8781316788803793485836) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 963869282075574312) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 981890278997311552) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025162959) (lf 1103478676735262756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440987) (lf 6272631657866327261206) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 94567060717612) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 7527136367765052981292) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1008926171352268890) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 1130517868027969592) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 123154362990688) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 8043744285419708792884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513262256791060496) (lf 1103463281961631756) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3244301) (lf 6493929528659879837704) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 864776897073512476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 981890277923356730) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 1130504671606538262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522871) (lf 6272631652368769122316) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 6845579304) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 954875277900152908) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 1103503965503078436) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539303) (lf 6789149501329412243482) (lf 3539303) (lf 3539303)))) (node (node (node (lf 106507) (lf 100063611633675) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 954857687056285740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 123153356243040) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 9329115242) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 98964503052340) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 999873890375434248) (lf 3244315) (lf 3244315))) (node (node (lf 5972959253) (lf 981870487385358364) (lf 5972959253) (lf 5972959253)) (node (lf 66524816023605) (lf 1008923970718318650) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272279) (lf 1130494776270176282) (lf 15101272279) (lf 15101272279)) (node (lf 3342661) (lf 7969669061156398088212) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 112158239719464) (lf 4362346513) (lf 4362346513)) (node (lf 15235342531) (lf 112158239932492) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 1103492970520854566) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375481) (lf 909828284765110304) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 6494019616045590200356) (lf 548869)) (node (lf 2617548835) (lf 116555346772008) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8265105231896812109908) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219110) (lf 1130522264866586662) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 119856096297018) (lf 1269899) (lf 1269899)) (node (lf 94569476931722) (lf 963864886311043116) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921869) (lf 8053932132) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 1130514570298343492) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 8456699911) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 918834384642457654) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 1130517865075179532) (lf 14430150867) (lf 14430150867)) (node (lf 3440925) (lf 7231862342004387381256) (lf 3440925) (lf 3440925))) (node (node (lf 5972959241) (lf 1008892085149630492) (lf 5972959241) (lf 5972959241)) (node (lf 66524816023593) (lf 119853881704506) (lf 66524816023593) (lf 66524816023593)) (node (lf 50033349713947) (lf 1130511268944838682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293511) (lf 792714901499150356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 85769020735495) (lf 7231952432688632627242) (lf 1204363)) (node (lf 29140078370853) (lf 6845923368) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 116555346919508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291535) (lf 1130525563669954602) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 105562176995392) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 94566456688684) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 137997836353544) (lf 5436465227) (lf 5436465227)) (node (lf 14093884494345342271550) (lf 1130517869235929162) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 918834387998048310) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522401300) (lf 1130500273425743892) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3408169) (lf 6124985642184786214924) (lf 3408169) (lf 3408169))) (node (node (lf 120407194837147) (lf 963864884028997672) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 918839884214009920) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 138001997414432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391829) (lf 7674674278363839266836) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 8053391371) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 810742499382820908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712325) (lf 1008923972731666518) (lf 1712325) (lf 1712325)) (node (lf 974947) (lf 1103503966308384816) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 117656804900950) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 864790092555223092) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1130512367248523272) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 6789032397843495747592) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 819740902544556060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 100062672486454) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1130488178931875862) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326257) (lf 7231799293808627335180) (lf 3326257) (lf 3326257))) (node (node (lf 10537353364) (lf 100059450884136) (lf 10537353364) (lf 10537353364)) (node (lf 105565935485086) (lf 1008911877701107776) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708973726) (lf 1130507971080994852) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277151) (lf 7453250300183650320406) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 98965107179572) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 864785693569187884) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 119854821326938) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1103512762938409016) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 9060679780) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 8265123228703135580212) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712335) (lf 137998104789004) (lf 1712335) (lf 1712335)) (node (lf 3244303) (lf 6051225685288554807304) (lf 3244303) (lf 3244303))) (node (node (lf 2214780949) (lf 8265060165114212745244) (lf 2214780949) (lf 2214780949)) (node (lf 31339772813353) (lf 105561169854522) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 1130514567211335702) (lf 66526426882133) (lf 66526426882133)) (node (lf 3506491) (lf 7010591487311040937996) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 954868679756480552) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 963882478497087564) (lf 1597507) (lf 1597507)) (node (lf 15101264080) (lf 1130496976098770982) (lf 15101264080) (lf 15101264080)) (node (lf 3539307) (lf 765702099425329184) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 7969822192339821985828) (lf 548883)) (node (lf 87650737709102135901454371) (lf 117654858416168) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11953940565910645915652) (lf 963886876543598676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 58830516477995) (lf 1130534359494672422) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740152582149) (lf 9060565050) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131661) (lf 981879284820557868) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 8456585318) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16577650871) (lf 1103503967650562116) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 774704900767809564) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 100062672142390) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1130485979774369812) (lf 14698602707) (lf 14698602707)) (node (lf 3244321) (lf 6789149491433807593480) (lf 3244321) (lf 3244321))) (node (node (lf 32437673631771) (lf 85769021325340) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565532897460) (lf 123153356161082) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610245066955) (lf 1130522264061280282) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244363) (lf 972858889278324756) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 85771236130844) (lf 7453340383171314171946) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 7114375208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430036163) (lf 116556689129556) (lf 14430036163) (lf 14430036163)) (node (lf 13503584176538181550126) (lf 1130504673351368752) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046286980976582794) (lf 112159246712908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 819754095341912116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1130494775062216712) (lf 5302214727) (lf 5302214727)) (node (lf 991329) (lf 1103512764146368586) (lf 991329) (lf 991329))) (node (node (lf 46732801187861) (lf 774704905868115996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 954863185017077814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070630109332) (lf 1130507970007253012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))) (node (node (lf 981871590655615114) (lf 94565113888808) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576148527) (lf 8265096213702441074752) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 138003205521440) (lf 69825364418639) (lf 69825364418639)) (node (lf 3539285) (lf 7010456384819777716246) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 810742499986800684) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 819749698637578284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613961) (lf 117656200724566) (lf 1613961) (lf 1613961)) (node (lf 811059) (lf 1103486374658949176) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 119856096395354) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 7896161325630509187124) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1130517864806744072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178761) (lf 6124985639985762959368) (lf 3178761) (lf 3178761))) (node (node (lf 3691241495) (lf 1008892084880883740) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 100063612026934) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1130493676490096662) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 1008906378532012072) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 105561572802624) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (node (lf 3391845) (lf 738675003700281370) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 100059450884103) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 918828890037256236) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 119855224127578) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1103490773108179006) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 8456536075) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132547092496) (lf 981883683269722164) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206733) (lf 1103475376589717516) (lf 15101206733) (lf 15101206733)) (node (lf 3227927) (lf 747672307484590088) (lf 3227927) (lf 3227927))) (node (node (lf 2214780937) (lf 918820094346887196) (lf 2214780937) (lf 2214780937)) (node (lf 4362543159) (lf 112157300195386) (lf 4362543159) (lf 4362543159)) (node (lf 8120901719) (lf 1130522263792844822) (lf 8120901719) (lf 8120901719)) (node (lf 3277119) (lf 7674737324360576057356) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 105559827677224) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 981896877409255500) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 1130504672680280102) (lf 7181492323) (lf 7181492323)) (node (lf 3359091) (lf 936838887815544864) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 810733704162213916) (lf 7010591501604692099110) (lf 1138821)) (node (lf 15235063971) (lf 119853613269032) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 981901275053113428) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941709) (lf 1130504672948715562) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 9329115194) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1008900882584829996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 1130480481410842632) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 1130514570432561222) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 918820090991149084) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 864791190724673590) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 137998641659924) (lf 14698569875) (lf 14698569875)) (node (lf 3359011) (lf 7453313342881852227592) (lf 3359011) (lf 3359011))) (node (node (lf 50031738724379) (lf 85769960865820) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886417588) (lf 8456536122) (lf 12886417588) (lf 12886417588)) (node (lf 1126021967331868826) (lf 137999715434528) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440973) (lf 7231862348601457147924) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 8781532985775163473976) (lf 872488965)) (node (lf 98967590576290) (lf 8456585256) (lf 98967590576290) (lf 98967590576290)) (node (lf 1630405) (lf 981902373356781654) (lf 1630405) (lf 1630405)) (node (lf 1958097) (lf 1103490772168654896) (lf 1958097) (lf 1958097))) (node (node (lf 385041) (lf 116557293224020) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 98964100038708) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 1130525566220091472) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 810733701679185948) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 963870384271835190) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 1130514567077117972) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 864790088797028392) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 963875881427320896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195735) (lf 1130494776941264932) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490135) (lf 972859988789952534) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 94565114003500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777801) (lf 1008926170010091610) (lf 1777801) (lf 1777801)) (node (lf 2056437) (lf 1130512370469748792) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 119856096542810) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 954862084163272756) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252525584) (lf 1130525561388253192) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3326217) (lf 7969660047360073564168) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488019) (lf 7822284264148849655836) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 100064014827574) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1103478675795738646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408183) (lf 765688905285763084) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 105557411708968) (lf 6375612447) (lf 6375612447)) (node (lf 35737953509409) (lf 105561170198592) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332689952801) (lf 1130517866685792292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539301) (lf 6272631660065350516762) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9740061023700435124228) (lf 981884783653765174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8265096202707324796972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982156300482) (lf 123152416686176) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007221) (lf 1130517868430622782) (lf 2007221) (lf 2007221))) (node (node (lf 5436219409) (lf 9060728934) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 98964100382772) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 1103483073171226636) (lf 15101206673) (lf 15101206673)) (node (lf 3522841) (lf 891787497707929608) (lf 3522841) (lf 3522841))) (node (node (lf 5972877321) (lf 954848890963263516) (lf 5972877321) (lf 5972877321)) (node (lf 8120639543) (lf 116556286296122) (lf 8120639543) (lf 8120639543)) (node (lf 8120967257) (lf 134700509429786) (lf 8120967257) (lf 8120967257)) (node (lf 3178821) (lf 6493929535256949604372) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 981896874993221672) (lf 6509830173) (lf 6509830173)) (node (lf 15235326147) (lf 1008918475173527628) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1130511269750145062) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506547) (lf 828753594659684384) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138823) (lf 954848892238331932) (lf 7674674288259443916838) (lf 1138823)) (node (lf 12013887651) (lf 123152013983784) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 1008922873220038740) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324327) (lf 1130514568553513002) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479126669) (lf 105562176946240) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 94565114363948) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 1130485978969063432) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735135) (lf 1130522267014070342) (lf 8523735135) (lf 8523735135))) (node (node (lf 14161207443) (lf 85770363011100) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112755220) (lf 864791192469504054) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227943) (lf 5534689831825006821388) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 94561892663336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8053932090) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 134702522892320) (lf 1826911) (lf 1826911)) (node (lf 3244369) (lf 6494001592850987663380) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 123154631229480) (lf 8781560015069509140550) (lf 1409392645)) (node (lf 98967590576260) (lf 7896017206044386557996) (lf 98967590576260) (lf 98967590576260)) (node (lf 14027382921) (lf 1008923970986836054) (lf 14027382921) (lf 14027382921)) (node (lf 1941681) (lf 1103496269726875696) (lf 1941681) (lf 1941681))) (node (node (lf 647199) (lf 981902375571374166) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 7896071253637961613364) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1130507969201946632) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 1130534362850115672) (lf 3252619) (lf 3252619))) (node (node (lf 810733704834072708) (lf 7527091322972686172188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 981884782781349942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 1130522263658627092) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211569) (lf 6051207673089068548108) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635348) (lf 981883680853491752) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691372719) (lf 981890279936835648) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 1130500274499485732) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473755) (lf 7010501420816051503126) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7231862348606289805445) (lf 94567329153068) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 7822284272944942678060) (lf 31339370061863) (lf 31339370061863)) (node (lf 50032947060803) (lf 1008926171754922074) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 1103500668310323256) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 123153356161035) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 1130484879725854732) (lf 14027448525) (lf 14027448525)) (node (lf 3293453) (lf 6789077433839769534472) (lf 3293453) (lf 3293453))) (node (node (lf 963857191810515078) (lf 864776897476165660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 1008911876090232890) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1130507970141470742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3359035) (lf 6789140486433576091660) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 7114014760) (lf 4228112407) (lf 4228112407)) (node (lf 12953567416) (lf 954875279242330188) (lf 12953567416) (lf 12953567416)) (node (lf 123709958062288) (lf 1130525563267301412) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359083) (lf 6494019610548032061466) (lf 3359083) (lf 3359083)))) (node (node (node (lf 221195) (lf 100064887242806) (lf 221195) (lf 221195)) (node (lf 96218878664867) (lf 954857687458938924) (lf 96218878664867) (lf 96218878664867)) (node (lf 981896882577490058) (lf 123153758896224) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147479) (lf 1130534361105285182) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 8456585223) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 98964100431924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1103490769752735756) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 6125057697579801018376) (lf 3277083) (lf 3277083))) (node (node (lf 3825377289) (lf 981870487519576092) (lf 3825377289) (lf 3825377289)) (node (lf 3825639465) (lf 117655797940282) (lf 3825639465) (lf 3825639465)) (node (lf 15101272277) (lf 1130496975293464602) (lf 15101272277) (lf 15101272277)) (node (lf 3162439) (lf 6272586620770541846548) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 112158642372648) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 112158642585676) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 1130514568285077542) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408249) (lf 6272640672762163413028) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p42992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342c13a90fb1b66039c86582cd00fa0a2c34b829b0512378c00d802d006208640208e0f1512364c0dc80930db21adc37c8317078e03740f781eb09023b046ba8eb1021616140d043179512378c13a90fb0cd6195c1ed8e690652096c6858db31b2607240dc8911062e04fc6a250fb8d320ab4158808905a643da87ac2750d32031406480cb078e0bdc87a82ad21f30ac487bc213051143d613a80c901960f1c17b8e4d079a42b406680c505161a5c05080fd01f211f475c8db307ca336c75890cb068e01840418e0f056e098485e50f38d6e1e6c26b505589061a5c833849509263a9474a8eb900ce12a41f490ef1d8213142e485cd0b9e14d482a50f190121dfa877c4a900ce077406186e30dce1adc35f879b0f0613542d08424a1db030c875c6fb2177202c372427584ea39a46d990eb03d642ea875c2751b66213c734817b030a351466d804d213e01e241bc8370dd5206e0428087039220a4138881aa17f030c85f870ca1d31a5c873c087035d42e685c81b9010a342a872c3c307960b341f2484f8cd6197c035806d06be42c213ac27500d2035c66d90e31b6509d642782751c9a0f6c1e390df81920bfa13ad0d11c5609d41468de3051e342c4278db321be336c871d0e303d64382871c3cb069243860b78d74a1bf015486ec0f900f12a260f3909a909f09d48688e2b0196036c1668e4d051a0a3c6f18d0b00aa213c6d986c3150305e40b78d451aea2156089815c909f032c8688e2b04ea0b34726828d1bc60a3c68583491aea01546d9816f0d8701e466d43c58fd21c8213ac6c310aa2a2413a838d21622a041e5427590aa2a241ed8e4d0d8609d41e282371bc608ac12c884f1c1e2a041a383ca95131b0c13a83c51cd22a2411b8de30456096c4278e0f15020f2c86dcdb306aa42ee0b88d74951339a413a866b0cae0ca4195805904720844707825f04c6336c8348e4c950309d40658a8090ab1b0c85d83c68d8721543618a88a17709d406580d715030b5c1668e0f1c9a098412c8cdb1bc6215e027807890ab1a5c42b8855219a434471586690cbe03240f781eb03ce3b046ba8d93021642ec75890671d4a15842a08a80a1af203c3f74a898d2e19a432f81ef03d6079c7608d751b26161475890671d4a15842a08a88a1a3022486850d381ea3ae282fc49308f924a6045905e906f091c419c6c70e451b0e34b86690cbe032406780dd03de07ac0f38ec11b2636cc2d585a50b0a42e4758906708fa15844948a830392124c2f142758d2e19a432f89b3135209d436181ef03ce3b046c985ab0b0a269c75890670ac11b0e4d986c30d5a2682418c04b00f11f8640687e08d8709d46ba86c31cd205c46d946c3879a26bc4cf883721a238ac1398831106a1a5c4d490cd07b636cc72690bd01e63ae486184a5216a11943618ec11d621724278847c84eb26bc4cf883721a238ac1398275106220cc41a8697135243340f590c51b26065c4878db30392071c029811321a6435c1f290d98692057286bc1eb059a03ec1e580e1015a0ccc1aa84a509c6383c75c824701ea435639180c30d8e1baa869c1eb1b660f0c4d083c706920b3473483d71c99431634b90c4a1a30b4c14250cf89de3ae211bc237003608fa866cdb32197073c34b81d103a6364c6ba90c9810e431205dc0bd0176431e1058246a18b046c0d950c385ce4306061873d217f202437150bd8d2e03dc173873d0d6e1b8c06184a7095242ca361c69701e60b9c39e87430d6e1b0c3718711018642d476085c90b9e080c0da90b9035e364a85dcd931b6642e485a807f0d2e16145468a5304e624ac0d081c9038e1bec37f8053015a1aec36184830dca1e4423480c307d603d474a84971d7142e60da81b70372351468590b780a602a285ac697096a12c4859cea520ce3ac2858c0d501ae0f2a857c9b10d5226ca856c0c901960f2a855c06d21530b5c853c211049d42960f5815ca14701b416b90a18422094284fc0cb01fe42761f283c6a1371a5c84cc08703650f1654e86a915350f0e1e280db0785425e16d863101ba0f1a3aec675083214b2365c6cb0eb9422e845875e843b086c10e8672a12b065c0df50938ffe1d2e406874aa12319dc185832aa11f0854019508d80aa08e23aac80f0ea9422e4078748a1131404291434182a60d023f9c7f30ca51ee627986448e0f1c1c3d4c8010f511c0e3dc880f0e05421e02c8238a10b162c1d087c18f821f2c3b35083901e1ee2840c6550d3941fe0cb83a4a0fb1e943d8c80f0f6141ee094831a8e9b20043a6507987c241de17e82f501c141d6282858aa0e718cc34e5071805a00bc2f8506f813e0722836c68d0ada41ae0a985428aa313fc29041258aaa1544092506980d203fc03c455f87f2157a833c08b09860fe42405065827e00b411d50638e36202439e5061819203342e44215842a085c339505f898a120282ec327027d416e26680e08a33046428c44d9894e136282cc06900f11f1640487c4a0af044c0a05055884a13543bf905390121e6a2afc08b098611e22acc55f0cc615622e3cccb0b0a335a248c08b07e612422e2c5c701ba1712828c4bf0b91124624884bb08f1413e334865b0d39413616a828485030864140504b8ffe1f3e40687cea09319a432d90478c361a72822c4630b19139627284f701c1410e285850d006541062d085050b11) (q (ReplayFast.packedGroup 6 0x11f468084931d35462607980ef194d461e5eb91858d522f628c1c1d303b235e28c0c28d19d545fe6ff86031d2d1cfe39f8096a2fb202c36d50c1a1820ba28bdce0320be33b28bcc333218d1b3634b8d7d1b16180c8338d88873b17dc3e686cd0fde194c1ce91778d522e7a8bace9b22823ada8b9cd01228234228b8c5f721af194c86b87cc8d3f1a7c636516f80aa02a28b6c80b0e554486890871ea28313248a0516b83a206e4061809522d31b8c40486d8a2cf015c0565165810a012c0545163809601340e55161806e445403b82490d9e004435b877f084d417e25d905ea2bf12cc25b8e96a2bb45748a58723222a1b1c66587872291457634b8d7d1bfe18341f68b9918ca109c0cd86c98f12030c36486eca22b1c6c39186b70d8e1b3c3c39114a2b71afc8acc6e70185455e06186e30dce1adc35f86cf0f06445688a8076a2ab1fec3c15153853e0a128a8c7230f921e1a8a7c06500ce37ea8a6c2050511452e1058248a2930fb421351479c72451630183ed0859417e042869720bd450e1f685410859450634b9134a27f180c213513da1360b4c89dc02d051144e60328247218e0814709913785a60a2289ac5550b9944ae34b84b3096e442671e90671c71431630683ed0b0a11ba67cc08721890c5e8338ea2816702cc87d90d104ea0c5c67c9108a24b041c0858a891afd442670b83e51b360f0c1aa81711aa933e613a80b3062e43ec16b806d22120f941e183c706aa03240f381c919f244ac6ae8da1224a059c03c804d1a5544ae147912b1a96351c1eb81b9124944ae0b581711a2e443c89551339b12419c6c54cf999f2339c0b88ce0a26303dc256911ca23f447c2568ccea25f01e4026804f1a3544b6252911c8e7f1b6c405873ea21309d405983172211443e0268078a21b022c25d80e0a21338bc1f28d9d07860d540b88d58862f43ec86882d700da1a5c1a383c3215a0f2c12783cd019e03740e781ef03ce006c0188205042207242409109062e36746c08cf51b7e384c7248e3d03721614148892a862f018c8968317221a0a341478cea862f018c6e9910f062d44b60e4869719e236ec6bf8d9b1c3e389c14981b90b0a24aa884c1eb019e43448848d548167428c059512b82ea329a894c211224f01b412851259b4205bc65d51238dde44863fd86e6a23f0aec86d911d81861bac17587458d8e1d1288dc0791945446688b8d9103c2351a88bc1d903ba35ca88ac007084d44463068d66a21701fc0408d7ea1b703dc0778cce81670b5c05983c707960d1c1f240b3a1b60b5c03680c903d64444059824f068e20c4885511180da353c6cb816702de346c655805300f102ce0f580c9016636746ac816f196e1ca6025806d00f102ce13a82d7010a440486d91150412079c0f581ef039e037434c82ab00da0a3488880b307ca0f0c19987288167021434b80b301e603dc8868dab20be36a2394c2c101021a5c3948d791a9636c40858063097244340618da90dce419c35f8da70dde214e2a081548e530b0404091170e7a1adc371872904f244641eb885314d6188c06151199aba399403184b90185445e16082e8a22b07ac6aa8d9b222605c470b511385ae01b4888c347049d1bfe3f486fea21f099c146910d00f2332a886c2c101021a5c259860d151a09e439586bb0dca030c0798d790b0a36c2885d10b196e09a4717510b84ce099465d5109805a2a24018869701ba07bc0f584811ab2353c6a38d671ae60a3430685851519436e34c82d7010a440415590daa20f032484e50db8036021434c864501fa13b405649ad84e2278c30f89dc8d8726bc4d9861f13590c5e16080811c7a374c6d48ead051a03cc25c90c284eb1a6413a8317010a1b0c86582d721b60aac880c2190511436e13a90db05f20f0a86dd0cb219a436c73450f58412020424b84931d2a3ac402483eb002543361ed83470785432e3618de3062e43d470790cb04ba4402865d0cd2195441619983cd21f9440e83182e6a1971b0c6f18e0f040e019418b808521ea09d48658e4d059a0a747158081057a440c88283cb078e0ccc1ed82470e3e1fec42786e701c21294061510584ea0c5c14e8e2b057a020403281ef03d63b046ba90b501861b9c35f871f218e0ccc19b83c307b639a2881c3171b6643d4076910199b6012c82c50cb8d86378c7078207062e021413a828b0d320b7c15582d3051200b45448d9300fe432c54080f31b6543fe2ab815ea1970b4c18b80850512008c87a84a5216a03840f78ec095030adc03280c321861b9c1e686bf07861c7c19982468d870c5c87a827505160a7c15080551c56393404082b5150203540e781ef03d63b046ba8db3216a018c07980c30dce1afc38f90cb1c1e1b0c86190c7079a0ccc1e146c384c21b0a865ca8103d635d46d980db01aa0844127834702e239a2540cdb32196035c54090ff19b52a0686582d71c1e035c540831704ea0a847268261053e38ac105806501e60ad41458333048e05bc38d8d750d6e0d2439e8e6907ae0b9a87fc31700aa43d403c50fd85ce418c12350e390121c6a865c31704ea0a8402a90f5078e0f94871905919b50c5e13a8699062e022406790fd055d0c5e13a90fb1b661a6418b82af21fa07ac6ba816f02ce432a87ec27521f636cc16683c707b639a40bd81852197351466d805920d1244640586fa862f) (ReplayFast.packedGroup 6 0x28da903c0ff221d48162408e72a4030a2470c51ff879a48048ff8ba094cf295c55283ab14cd480e9008b649497295c55283b31495480690083a907662f62900cb5507562c6a8ffc3ad161d47f634c91fb89de19128fcc305063147de73984b31cfd47c604391f0a3eb1aa457f51f383ce0f2a8f8c287050a00b406d909aa3df1abc63f51ed8d62324a67cc1e519f147ae0438697022a07140d851e9860e0ecc1d051e782de05a468b46bf8d7e42ba84ecd7f0c1a362a35fc2df213a02cc34c91e704be09ac35f8caea3cf0b7c84e80b3017637bc13091e71975427e064909ea3cf0b7c36351cf809e473a2e3c5c7194516b60cd85ad1b21427616d91e701760b7c84e51e785b6472a8f1c10b2245478626080e0a24b0ad415b8de690a7018c7138e1d224a078442951db87da004a05dc2df017601ec16d91dd23c2478c1a38d531b32476c8f2c04d239d478e05d82df00f60b6c8e583caa3c30b6c8ee91e100da0d1c12a51e19aa636648efc1671a3d47760f583490795476e0b78caea3b303e48b251d785b618c28eac115151146761089102921f032406790b6906b20d44878cdf036e3392487c1bd0372344a41acd171af206ec67346c392621aa449740bb906a02ec36182db21a20b7c32b8669239e0064025804d009e01448ce8a8921b2072429880f323a6442c12c890ea3a7346c0b38d4e921f4344546890f134a04ac69151cf80d201e40668630906b02ec36190d1231220d400c8a89221643648e78a8d04c2468c6538c9f00b247460b38c9a906b20d48e890d980d607ac86c51d1a1a220d4544910b0d86462405d91cf151a09848d18ca7193e059c64d8327047d44b68968630a39f32cc8e6d1991b352a3616d820b151a2a0241ac6c305b620d48e5c0dd0c61440e1938234906b00b436182db231202ec15b806507960f1c1e6838d046a468c41a90c3151b129431840bb8d860b6c15b90d10d2e073c05a91c107960f1c1998349079a0e348e18087213606bc0168021003204540e6823521ba468c88180ba8d87467c36191c7039e426c08a8019010e1a5c0d78069151947266d481d31acd471e03481cf238e006486c91c2a38f01a48e351c580d247128e3d1c3238b0d248568078a3670c148c94a8da1ba0732361d19f039e1a5c3618a8d135e295c13091a30336328c84d91a1805a006411c46c3a33e073c13a90d1238246cc8e1808721364684016801901be0f2c1e3838d046a468c36151c3a306351c0e88d4aa36709d48cf81cf19f2470c0e891b3194d470e8d98ca2a383073c6cd81d103a635fc67c8d54a34318348d091b384c21b0a8d0c1cf0d2e327c66581d90902328c017909aa33f0b7c315462780ca1ba439080c30c4e09328c0c0c321761caa4d6c6b114d5246e8d0918119e118ae31586c78d321afe22a86448d7712dc25984ad094a462c8af843f1d4d18ae4d6827500f6246c8cf862b096612dc413462b84ea01ec48d89ad233e03cc03282bb236632cc04080c30dd61b1c3f586bb051e18ac64b46bb80ca09d415d808101861b9c35f871f0dca1aec395820b04f218344138603049a0ccc88e83cd078518ae15d86992382332c306862b0c06331c21e8644a3831a6482f8644a3670224169828505120a2c87d829f005a08148d18a89150201fc651519f81e609848cf808905a60a1414490fb004600b40188a89236646d403f91bf82de351a8d9c697094a12b425984b909023a9c75680fd03de03828cfd1b3233e12cc25b91bb237b05bc6b351bb8d2e419c8dcc16f1ac546de34b8e1f20ce38728d9c0812331467e13080f30d6e46660b78d548d6f019415d80c30dce1afc38f86e30d6e1cf48cc49ad80f6019413a82bb0d2e467c8c48ca704c246cc6d490671b4e12dc3018843145e46d46cd89ad218146ce03282bb010612cc06186e30dce1adc35f873d0e3e46cc6cd91b581120b4c14282890516081454051b380ca0aec8ccd199218d46c634b847d2316120c01b8094a35f082c301824ca35b0194863824b0c0638728d5c0c32353448486351a78ff61c7a8d2cd551a4605a465951a384b2098465551a185260a3c6dd519f80d2019415d919d00f2032406580f902020f1c87d8ce71b560f34868807d22620a3c6cd519d8032012c027804d151243ec67381c91b2e345c6bc81bb05260964487491b83d60d2485683cb01a2037c169806b1236366c0ae8019022601e46918179196546563fd86d2923733e448d8d7919f201ac0ae8019022601e4689913d82f2328a48dccf900d61a5c0ae8163003200bc08980790902071c8ca913d1936246c69b51958d2e329c6d4891b84c218344ef8a19032e246a89ec697036e05e40be8ccb19a618342a585c71301209e34b8ccb20ce331a03dc275057602cc8ca807b233a01ac0f5834907860f2c1e680d101be0b4c6f3815d19f235f46cc81d1232e1a5c01781130902347c0e38dff036e18344138981018616143718e0b0d6e172438685cf040501ee03d807f010235f46f381e72279465607180ef195e01a48ca519d8166354c6cc816f02e632bc22b8e06a33718346ff519986660f0c1e682eca32f1a5c25984b71bfe419c6fd512380c6030c8918154a32b03bc0748caf106233b28c9c31921160e828c8c80f0ebd463e1f984a2a1b703bc07490db20be325a8c6c0dd0795462e34b808b20ce))) (q (ReplayFast.packedGroup 6 0x8fe09f81c9054208fa8b7c14f069a0f7a5a0c8571a26053c9048b41227a45bc335865f06b635f412e8a4b1af545be0a79209069a360c1c2838b17ad44f68bb8d46a1531e8c3b986e096830b346bc83c703d646fa56bc7310f921b7a557c0fb05420bfa525c327072d25d604280fb054245ba42bc857194635e40be84571b1d24e61a383e090f30864168828890af05e46bc41ff83fe2b5c095893883ff04a40968974829f195c335814f074e47fc9018ab510f207fc90d83e11496344c0e38aaf0766266c41a80fb025205e45808ca310ae0cba557c14f23fe480c1d3921b07c2292c0ff81c7128620d407d8d13156a4824557913c9497053c8ff9203074e486c1f081ff156a482434b8087149647145a081e9035e073407d90a9155e479c64d50a9a412053c55a81ff2436059c8e24b41a412053c55a81ff243647145258b4102ce350a5a0c69716762d548ff9203074e1a942d28b412152059c6a251c594962d5434b8b3b19f247fc90183a723be07a46b986a50b4a47146ba51df99f2477a362c73100261f2436251ef9ae61a946ba4a4b99f247fc90183a707c221e432b866b0766292c90e8d53111e0cbc8f78d4ea43b0ecc1228c8ea3bf343c04391ff24060e9c1f088790d2e06bc84d81cd003203ec03c9224a3a70b2c1274a4b99f20cec8ef83b323fe480c1d383e110f2195c335888f065e2c0490e8a4b044e474a90ed1ff05f2480a90dc1ff029e2ad443c91ff24060e9c90486570cd6486c1d983e11af233e46a5833b1b32223c1978d9723df2c0411382f915492d1e8f78c92955f21e432b866b0cd201e40278051065e14c45a38aaf165608ac0968d1aa43721ec0ff814f156a21e48ff9203074e1a5c1f08d791a2e33e46a58169194e03fc03c91c78032012c599c1cd036107fe0a78ab510f247fc90183a70d2e07fc0438cf923d604540d8909b036a036c06e81cf03d223fc59991c702de36c490d8b5516761a942d291c51b65486e43c833b04aa36628e3d1ff24060e9c1f08699192e471c19d8caf111e44046558cb3055e0a4452551c799ae47fc90183a70d2e2d5459d86a50b4a336c8e2d0a916812cce8c18d6f0cbe19a46708d4b1ae6327c03e80e700c247145998561238e1a9490cc6311ae9471e2be843b18fe175c6b54b3396660ecc62951c5a3fe1a5c8e28b550b562cea8e2c697075e0ecc63685a10b5242fe85f8202a3271fa43745183a306352c0c38c9ea30705dc0b98ca69adf35bc6d7816f19a514e62f0865f0cd2156c6a98d991c16381c29c85d3188521e648083b310f107fe0a791ff24060e9c0ff8d4722ee328c034804d00f203fc1f0517782de35e247fc0c901aa443a0ffcab5029e47fc90183a700d6044c0ae8161039e07b41f08d791b2243940ff8d930c7636342eb8c7f07662d020ffcd790a6a0b1c35284b9120623fc63f85d30bae07dc0ff8d8f1b1a266c061854d03921b9c6c4905f0ff6362c3c1911b87da1092872c57d0bc142a61f0863b0bc52ad68bb8ba0911f0b2c853462b874e18aa3afc3931b0518ae1c983de829f18ac587875f2452053c1c98e50829f18ac3af8ab5161e48a4447889124120f0c854911b03ce0f2c16b82cd029e43948c18e2f04b2370a0a7c62b161e1d7c9148ab507864824448888f2152053c88dcd13038e04a44a850a98d3247546c18ac51b0242a46bd822704b202ec6be82ab05ae4402854d1d5158a360485690a900b235f4130911a8ebf18ac58792090cae19ac3af83290656487c8c9836d1b0a43945b25193911e22449104ac587b60f0a3afc62b111e224491192270cae19ac197862b161e223c1e1814f238918ae3158b550d522d4a315d21d060e1d7c111862b0786471c1b2921923262b1290cd1c7242a0c9c90d462b8ebe18ac87291c7a45239428c1d2291bdd439685883e521ca0b340f381eb1b06351c19b90a71af918ae904918321620f6c90c83cb05ae0b6c03d862b23aa053a315cd8104c2328c8e3862aa433460c85890ad0ebe088c0f381eb1af2351c0b3816f225e328a8c1d1830ebe48546c2922b1c66368c90c9213810e1a5c0d99213035d486611180d5019248640b7912f197d484e0168019022a484c11a522b85be0f828c1c75f064e460c9135213854207328c1c75f064e42c40a7918280f701ec6f55183864e47123afd2090cae19ac3af8329065e049c1ca922b23aa42c41ed9213230635ec6c082590c5635f416d8254a45719ac32b8329065e3614043811521360354911475f8ebe48a61b992088f7720343dd475fa4520c1c90486a924560e843af880f0e920c641158c86a45747d4914c307243a48245ec8c9306ea48a458083a10ebe203c3a4831904563222914c901120a195c335921f24460cbc8e2814f244f486c90a414f99f20f6c0f38a89215a0f2c00c82db00f2489c0a791e70c5632da913cd4b242648960bc8c9ea38b36146898d7902ce05e46a38ca3009e4712911c1272442361485692131af205bc8878ca2a4431a5c08a91d50362426c90a81370192368c03c816f197d487e32b866b1ca2360c8ea832aa43b0f341e19209070a0e54728521b9a5e48660b38da2a42f1bac06152159b0a33e46af5213a42207ac67c834902ba044c68952119a8e4754687520f9aba33e46c147a7901a1e9a904d20914694836182831aa4170c141d052098d52) (q (ReplayFast.packedGroup 6 0x33e46a591eb02f2343a931c08100fa3554930d24b19c1497634b84b1096a359c8338d62a4b7079c19d9244a4a3079c922c16f1b4543de25880c2a17738cc19d8d589a7f0af410580810dd21c84061824d0c4218c485a8ec0847f0b348f940bb80ea0e2c05d826104ba08fc6e18d3f1c5d36fe8ff8b649a7f48dc70b82bd01022d065a08da09a4f004c06190bb0d711cc63e4873096830184335865f02f205bc0c38d2b1aba483c730811300d6074492b8e651682057c0b081eb06b52d0629a854d1cae12d406186e70ff61e0c21586030c7239a211fc0bb04ba098411f82b305860af44a48d3f246e38641ed8daf1682344a4a4cdbf1c26022487b423f81760974130823f1b7e36740bc816f1a4e3564193841107c20e5a11fc0bb04ba252411f8d3f9b8e365c6d78d3e847f344c0bc8d3f047e36be1a48ac4847f33e46978327047d34fe0b78d5f07b62d02689cda307b60b341cb91dd064e25568df8d16929302ec12e86991292049c0c08179237e36bc6cb8cf9246e071c6bc8d9b12ea0e6c6738835089611446d284a324a236aa4a4c3a70cd6197c92d923712aa0e5c1ca832706c6348c67c8d13038e0e6c4ba88350d6225224aad25b074e19ac32f89551a2e0c9c1c9926106c5255692d923700ea01840b781871a7e0e4c1938d0f1a4633e468981c7073625d441a86a912a934fe1e69237074e19ac32f833306c60e3467c925d24be498468981c71a7e350c1cd897524ae20d40839244a4c333e411f525f9a463894713811324ad497667c9237221607541e6925d24be348c11fc059022608fa92fd25f076e0eec1cd86a50c72364a92fc7710f921bac06184b9216a0b3c318525da46e0f340ea84a52216030c37487e90ede0edc1dd86a50c72495692a8d92a46f084c91b525b8176097403a80611a36365c0b781871a9e376c08992571bbe33e46bd8d9724b6190c6eb525b80fe075491fc5d7247d4966404879b09b5495e03581ed0a96057a92ac39b1c55494e0b48d26a4a3122c4a5524583b601fc922477b8ff61dea05dc0bb1c0e061c6cc524984260ab2923c2c91bcd02ee923838b1bde49246f980bb058e0ae470786391bd5492692484118226436205dc0bb19da491c9288d7d071637bc039807500c237cc9248d990822494c6f583e104ce0e5c1938db6882306e4089806b00fa104406186e30dce1ba440487fb0fd21b643c1876f01260a2c92a815f02c2033c06d8333050a379c1cd86a90779495629a854d1bf610941f4844b1bed1e263b98788a4a333e4924523d82de3662208c4111be6076c0ef923c882347549278d7c8177491c1c58def23d635f405d8411249f07446cc40bba49e37ac13382b905c244946db8df3053e02ea927c2b32496379c1609250a497021414e82848823491c8f58d7d071637bc208924f1b6e0c9c11a83931bce492c6f9839b0d522ae2927d1eb1afa01fc03a806104ce37ac92980c30dc620243cd844b24a6021434b8df70c86380c26d84d7090612146ff847d098a36642eb8e0a8823491c8f58d7d00fe014c042838b1bde01cc03a80610cd6197c18a83970726492c1b183e10226051428d852b1bee493c11584110ef2202c37280c324a7465c928c6391c1d104634b840f08220f9c1f5848308fe37fa927cdb7249b0a8411b524b869249266cc816f1aa5491e68f81791b3149161db819f0ee21f243805093a12647e2921d169018508d602a829f042608d2920c6e5018543ae1cd80c321d6067a91fc4ab20a7030c26d90530dc548f66be8cf91aa548ee709839b1c6548e60448878a46f022414d8286a37f05a48df51838422444a6b7d1831add4296089806b214948d61cd819ea46705a4695523181da03946ce8d9712ea339a917c0370072346c66f89751a4d48b68ca86dca4570e6c13b52298a0a16842c552278b4231d290dc06d111d48260f391e7859a0f1a880d193018506be043869705960bfc06480fb035e426c08a81cc9497021c34b801900b20154599471385920a222d1c06110ae33e4043814f0666482434b866b0cbe292c1e691e701b603740e781e703d20d8c8808075243631b4481922702f205bc68792151ae6355408a82bf03620eec0da87710f921bac38980c30b46080a913c06119f2021c34b8d4b1b4636c46cd8169057e345c1dd81150ee206c43e481b5244b1bac36f80c3095612c425a91b11b51486e0f383e103d2486c6d192239b624886352921d8c7236ca90dccf903ce0f840f4816f242a35cc35292078c7235d28f3d1e510ad1d864068760a3cb426c08a8cf923ce343c8dfc1791a95292e42b8cf9029e19ac32f8a4b06ba0d7c0f382d7078d292e42b814f241233e404386970cd6197c34c8a4b237e05e40b78d0f242235648f5811506c606cc16580c922020bfc1578223168146fe67c80870d2e19ac32f86991b3a352c0b48d1723aa47ac08a8363036601b416580c922020bfc85082ae9497099c5a08d4b1b2e05a45258d16968305e40b78d0f1496353a42bc14f24122d046c08d7910ae328c13582611b0635f41a691be90af2d0442b8d130d3201a40268079019604048f28644a3bf351c0bb8d8e9683215c6898b41227b01a49034b4199462d0489e91c587b6360c8bbc1851af145be3c18426a27b44f45a088571a26044c0a792090cd6197c8b7835b1afa0e3412e8d7b00b2) (ReplayFast.packedGroup 6 0xa2c142522388c235e2313c4611af20974130833b0586073c06e80db00fe3674911925b04160e6c58983b70ede1fa4313929e878b05bc1e28da2a51f183470c5063858a018407792709a27418c17643c582de4a746d8923d08c235e468983c5251e0adc15e8d9d1b364a6e17c90d0a51f11846bc807f039e037406d928f066e36841ed8d9d01de4a6c94fc6311b654a6e6ce84b9236a1adc6cd527f82de118493f929d253635e294ec1ef1b454a6e93f923d02de4a6c689c26304c209746d08d9d1a26365a94dc16f24fe36c41e683c51b454a6640689f78fe2194a1e2c10b247a05bc06d80610d2e1a641e18333078a36a42c2928f056e0af41628d9d1b3636cc9258ce70c7636ac24f848713ed4a3e030810b078a36a4258807f0296073c038927b0e461f2437586f3018605540788d6f0a8236ac21d8da6878b073c06e80db019e1a5c83384811b4e00c42a0828902aa366c37882bd078a431a93fc3cd247a05bc0a584610cd6197c1d3833b06c649fc8ff928f1af21c8494c89c793aa0eac4e3529980fe0b0c0e780c901b60184130825d1c92377c17f9237155e18e414586431c4e34247608eb704160e6c07284ad230209da390c33b0586052c03887211add4a5e105839b25270a2c13b4721821601fc0e780610d2e4a4c6d392971b5617742e2853502aa1bc43f4872124f609843218d9ca52f073c030869701e212a406191230dc614d440485c50f364a562e784daa52701fc0e780610d2e419c2a48da90b8a119423185cf0bba36ac07880c30dc62024948c79b09a94a3e1d3814b08c2167c0f8528b8d2e49fc1d483ad17152c5634b8b1517820ecc5ae505d80b24172944c28b121d4a1e17c83e0a4e70e6c1db520181b6033c102820b240146fe29a85cf0b8934fe01b81b90125345e71592371bc511862308d3f247a34fc0f48cf924724a1c46092811a2d230634b865f0cd2020403e80831b3633c470f91b720ce417c2a085610bc638842eb88c09a2f48e469f8d1702de366a68bcd3f03ce33e40e780cf00c21a5c9398175237e05bc6d08da32516345c15f8037022a030c0d886e3036a202436c809305160a449448d96a4e701c4076918901ca49cc6ce528d857e0ad4719528b99ce47ac68b5273831a168c07680f11b56339c82f92731b514a261088a4b22054a1e69f81e924ed4a1606e80db096618c476052838c1a3ab2940c4b9110642d293ec2c71c5549ce306863b1b6549961e882eca4c705bc6d450a781b603548534d3f88c206342d18cf91aa648e46aa8d3f066649946b3860d24c5499606e80db01aa033c34b8257890200c412b4d3f99f207a46b9925d03ce357c2308d532472355415f8d4b01da073c030808101861ba43f4876f1a7e35641e883bb0d4a498e4418d749a7f33e42308d5301b6035469f90a11a9d49462eb84da9a7f33e40f48d7324ba079c6af84611aa648e46aa82bf1a9603b40e780610102030c37487e90ede06342d180dd0192036c06786970d32088c4418d750d4a18341dd8d67079a11f424082ff005e0abc05381b091070374439c0db0c6111860c685a303d2079c67c81cf01ba036c06780610d2e19ac32f824106c6220c69f8d4b1abe35cc07682c324ba21cc93192650186338437186e50dce00dc404880b0ff61b6435c871f244a09746a792371aaa082c23081b1036a18c40498d7504e21a94589522581b6033c8638247229a3552439ccf903ce34fc6af82c31a9603b4441866b0cbe09041b1806107c2356413083d110e649ca69fc0711a7e489407691891b39489669f922504c205bc6ce5225910607a467c81cf01ba033c030869724a20b0c8df816f1a2e36c48f5811519ce06c403e81b524f61c8c3e49224a4f7036c06790c7048e45346cd4d3f83d234fc93bc16f1b61488625c90b49a7f34fc928888319f2079c335865f04820d8c0b7922113a949b6890824a9a7f06342d181e704ba34fc93b926d1b8d49de06d8d3f04ba488c4418cf903ce19ac32f824106c606342d181e924ee020410592810c1a49f493d8aaf1bbd4a060b7921ca4ff1a5c59f83ab161149f612e9223031a168c06e81e9110633e40f3866b0cbe09041b192770416020406786970d32183493d8ead08fa1204321918ea4f70b0c44181cf00c21a5c25c80c30dce1fec38f824d0c0605bc93ccda920ce369a93bd25b24f2377c31c86431bc649dc6eb4d3f84ba488c4418cf903ce19ac32f824106c60f349288d3f24b649ec6dd82f923e149ee0f49279a46e389c31c86431c56388493bc5e30d4a175c5a252758dd21fa43b7525b9b3648dc6cb522381da03c43218daa9a7f0b0c441818d0b4607a40e780dd01b6018469f87e90ede0eec0b792229107496c441526da46e386406e80db019e1a5c34c8aaf0c72190c73f860d1ce611f48c784809107079c67c80611a96357c07682c324da0f8485d826107a249cc44183b3115149ce67c8d4b03ce357c1e881e91ae649740e79271818649be37188090e7a0bb2936ccf903d235cc92e81e71abe0b0c6a580ed031a168c0e780dd01b6033c030869724c6030c37188090db249946708037237e343c08a81b1036a02540498483051611f48f88d671aaa121c306926b9ad618ec6ba5269879a499e14582fe88c333e46a580dd019e1a5c0178107022a12040098d0f1ace11840de8094a4cb)))) (q (q (ReplayFast.packedGroup 6 0x383c6c98db31cfe3b0485a807f01861b8c37388090ff61c6438f8d3f1c560a24142820504260a2c6f1825d0076091c117818506660c541c98e689a7f11846c9807f039e018485a80c30dca202c39586fb01ba032406786970736082c13b828b2172067c0d1800f00061614758906708fa3a94241916b1a16417c8778eb88e4346ec1e281eb0c42118434b87211c1639f46c88d3f1c4e0e6c83184b3096e0c5e18b8eaca0c734fc713820b08c2364403f81cf01ba033c030869701861b94373880b0ff61cac3c1827d0c1a3ab483384811d460f9c89f4d3f88c2364403f81cf01ba036c06780610d2e0a2401882130902377c756825d007612cc93c4721a3760f140f581cf00c21a5c25c872107c234fc903807f01861b9c3fd8783244a418c6cc8df31bfe37ac93dc6a524f54a861e88bc0a0c7036c950906304c209744a452a183d60f8406d80cf0d2e08141039201051225243528d9b1c3e49ee1e885851781418e25c81cf00c201fc06186e70ff61c7c37188090e7a07ac1f0824706664a84352927b20c636a42c2928aa543036c0678e191c660a1493fc28b05d149ee352906307a249ec945506380fe12e434b8bc120c649ee2c28e3ca40f0f140f583e1097211840e78d7d1b0a35e46c086a504c20f4445490629a7f0f140f58721097211840e78081240e35f46c28d791b0209841e890628e4312e48dd8461039e037406780610d2e34fc2d18d7d24f6442c6bf909d0186183483384810dce1b343908d88a4f711840e780db00c2492c91b8ce51af601f401b825d24f3030c92ec6e310121b3c03b4d3f897246ec1e281eb039e036c06a80cf00c201fc06186e70dd21fec3f487830e3e1f1c90392251a7e36646d18da91b36496c3528585051209742da802d24f614d419981609a7f12e48dd81cf00c201fc06186e70ff61e0c90392250dd21fa43e386e310121b641e281eb01b6033c93c86a524ba161470f828524960a2c69f8d04a4f301fc06d80cf1c320a14925828b1a7e33ea92ec1cf0b62175c92e926b8c86388292ec46101b61a5c92581c903ee261291ec6971c32387c352858518d1489606e80db019e018434b845b090200c41f382891bce44fc8db5207897246ec0e7806100fe030c37487e90ede1b9c3fd87830dc6202436c83c503d603740678697240e419c23e848109060f9c91283f309a2417c91e926124ba34040dc91b0a4c301fc6fb8ced007a06e404a525d80c244fa91ec0612479489606780dd0d2e0f140f584b9039e018403f80c30dd21fa43b7920709020f9c83386e70ff61e0c912923d9b3244fc6d352258c420f142f180cf0d2e03740f584b9039e018403f80c30dd21fa43b7920708fa120c37188090f361b6491286a507360ee45ce8b9103f6175c8d886031c05489673b85d709a9481e0e786970dbe488c9038e72a4471a941cd83d507711b7e34b86df1b4548763068b86a3770f140f5862108c2036c34b80ed01de03940788d791b4636c46d98d9d19ce36ac925905f1b361b7e6d4839b0c1a16145c343c58c420f1423081cf01b6033c0308d471aa635cc03f86df24ba46ec6aa82890062084c6a7825d110635d4162921d21aa03bc07292611ab1487606e80d50cbe19a43018d63243310c4220855aa1ab435412451bb878a037406d9219078a354c15e86211ae649742308d470d2e46ec6b392078b0a1a7e306869ea37711846a3807f039e037406780610d2e419c2408d6307ce180c21387830ff61b9c06180ed1a9518861e284610cd6197c0f781ed06c6357c6a38d530c42098412e8d591a9e48dc6aa839b0c7235d48dd82451626187c58751bb878a07b46a9862104c235642308d4703de357c12e8d4f246e35541cd8b99173a07b41e28d530c4209846ac86391aea11846a381ef1abe09746a792371aaa01fc1618d4b01da073c06e80cf00c21a5c30686231ace030c83384810dce358c390c3e70c4f1fec8b74621878a07b46a981ef1abe352c335865f06c618841e891ff2516356490386df08c2351c03f82c301da073c03086270e461f2437580c308ca12dc8dd8d668c4f0b0c12383a9075a278a310c3c503da354c36f84611a8e01fc0f78d5f0586352c076866b0cbe0d8c0e780dd01b6018434b8627049218843188d591aea180c6b190671ace12cc06186e30dca202440586d90e561c846aa839b0c1a09f2310c4611a8e01fc6af81cf05be0f8490188831aea188483146df81b6033c102820b05123552313c061078a07b40f78d5f08c2351c6a98d4b01da189c161871b10121cf436f82ed21751b7e0f683c51a9603b42308d4700fe354c0f78d5f0586073c03087230f921bac061871f0ff61db439686df0e423554105839b077209f431192068e4311840f68d4700fe352c07680db019e0a14925828b1a7e3382313c07f0586073c06e80db019e1a5c91287230e361c7c3e488090ff61bac39e876d01860edc1cd8d5505120a14018828b09020b9c6b38d590966129c93543c5839e036c030866b0cbe052c0b7923d24fe0f141d382c306760d8c3139223243a039493c872124f6339c38f924b0ff6366c3b69272a4f30e9c0a5846103e148761d3814b08c207c40e7833b0586189c911807f00c21c8493d87230f921bac061921d16371a5c25984b724f11c8619d9223074e0f8458a8721163549d693a80c2a53f) (q (ReplayFast.packedGroup 6 0x73c372880b0df606840858d5f1a9643346ae52d583de4b4e70c82c11cfd4b4613a82c123994b3e12b92cf0b3e07bc8af929ca59f431453383c508c207c486692ad02de43141e280dd01b6035406786971ae616144aa8d66a18b095c955888308c20f1491c910b039e01840a581eb244a386473f82c101861b94405878d2596431473952cb878a037406d80d5019e1a5c4aa5133832644ca963c2c11aaa389c2a08c390c4a30f2899d13303d6299c1e290cd258b4ab40b78d5d830a3572956cda1251305d46a55133836a095c955888314ce11841e292392216073c0308e191cfe368c16081b70372030c6978cfb0dca25d4487880b1b8e0a2c35c872b2265095e12b9268a3df442c34b92891716069408591eea51349541cd8d551c4e1a942a085b4a4d3220c1e280dd01b60354067869725722556956848084af4b1c23083c52472442c95581cf00c2220c93e80c30dd21fa43e382571c5638846cd92692332389c35285d70b61095e12b8461078a48e488592ab039e0184441927d01861b94405872b0df60e6c4aa819ea4d34b1c23083c52472442c95581cf00c2220c93e80c30dc620243cd80dd019e1a5c7108d9b2332389c2c285d71c3e1354917c48308f9095e23083c52472442c95581cf110649f453380c901b6035412b865721430e6c93446579b3606dc691425784ae11841e2923922164aac0e78061110649f406186e510161cac37d8657073606944aac00d04ee0a2c9624657836a4b1c23083c52472442c95581cf00c2220c93e80c30dc620243cd80c9019e38846cd81b919e2014c055848303ee135212bc1b508c20f1491c910b2556073c030888324fa030c372880b0e56299c16f81972142195c12b8005007648bc6dd8ceb251209da12bd2c704ae178c0f68955258e095c2f181ed0b9e0f1491c84612216220c93e92ab039e018406186e510161cac0cb90a10cae06d437188090f36032406792cb259a05bc6d58ce701564b2624184d484af0f1491c84612216220c93e92ab039e018406186e510161cac0cb90a10cae06d412b81ed259225564aa81b702de343a964c461078a48e488592cd02de339c6cd92c91b2d4b366aa8ce11a9e4b26487929384124a4a32bc1b91b36365c104829104ed095e44192ab08c20f1491c910b039e018493e80c3258e065c8508195036a1b94405872b0d720e9c06e80d5019e195c34b86990cd207c496481b703724b3c08992cb04ae4b3482b852d082e1204019849f040a243c009828b07da09dc70f52cf9a7635146a185d70d4a2e4212bd2c7078a037406d80d5019e195c34b866b0d32044c965813f02820ca429592cd069a095c24d52cd81ba0324067869708fa02ac68285851a114b2e1e29239110649f49558a6708c2442c0e780c901b60354029926919e14b261e29239110649f49558a6708c2442c0e780c901b603549348d9aa1430f1406d80d521414b1e3218a66a58b11841e2923922164aac0e78061110649f406186e90fd21dbc53380c901b60354961c25505fe0ccc1e683b6a4d3018406186e90fd21dbc372880b0e56094412a8205066609dc93483b6a5830f3417f52bf8036094295ec6690b3e197c21085610d2e2e2c5c08585257715046b352b9878a48e423092b78b464ad684e8d92a56734146858585256318342375199878a48e40f69198a55f1a5c3528585130949f615f927ca55b00c412852ab910612dc25a8ec103da43868708db2a553120470f50538bae414a951d29d1b61299e1e28a67254638cc44180b2a547299c951912b11063932953c60d0d422e82952c2bf0736003c00881a508ce09f2951c461078a48e48858a671c260afc0e7806101861ba43f4876f08c2299c6c083c5039e037406d80d5019e220c7268d9d254639240f6816f1ab14a8e91c8e13057e0e6c34b86a517160ef42c2833304ae38f2533c88314cd455e030915694cf299c1e280b31b464a941e29239016646ec53384612216073c0308db31636030c3738d791b360f843fd839b16d22d943c1860d25454a961e28a6701660f4c6d152a39636037406780610d2e187c6d490670902369c1f38426a503419c756525f8d5a31b2902c541224544ce1e292391c32118488580dd019e018434b803b0412004c13c83e70c1a4812533c3c52472036c06a86992266220c05983e12376299c85082aaa2bf05bc91250a7a2be3a942578eb094cf11841e292392216073c030816f02f2061c912925f14ce4a0414690a6a4bf497c6aa5281851e299a912ce7d03da357a533c3d114a2299c88e8a6b0c46364a8cec6e30185429e1e28185233a07b46ef90a71cc9481e82f8e72a33b05bc0bc818519c2353c6878d5d00aa4672528c3d107362942899d2810b3e11841e292392216073c06d80d500c2220c05981f12376030c37487e90ede44cc133826b240e0f448508de31af636ec352839b0771481e9038dc6a267030c37188090e7a48e4899926505da08441eb824f069a3942903ce51214f0d3485351bba51a0ae470c51338186430437188090e7a499470c828d1b8d42d631c8e48a0c7442c6bf820b21a939a634b84b1096a44ca69fc6391b0124661cd8b82878b037406d8631078918860dc85d712310f161e281eb0c421c8639082c5058e37ca390ce0f058639fa310d1bb078a07ac3108461039e036c06780610e42) (ReplayFast.packedGroup 6 0x12ac96f4a81a5ba01ac966858503362a0412b84ab25ae3a9a96ec6370336161403592cd096a4b7403f86970d324b7c04584c708fa120424183e707e6128c04692e305660b6c95c86c4a5c701fc0cd8585096a4b7c970c4c70c614b7e06080611ce63a9c16d91dd01e20f2c72c833306aa37fc15e88378416098c41b80c2a5bb18dc54052d589e60382540c06b01821a5c34c8a810116131c23e92d7090238641f982db23ba128c07080fb220d2a0603f80c11c3e39cc753808905a621e414283c723ba03c41448dff05163964102826315020be471e52cd8b0a0e6c966825705aa4b5c96a52db81c218ec96cc0fd05614b5e04482d5051200c434b84c709014b5674b84cb0c614b361cd819b252718dc25a858500fe030434b869924ba022c263847d0902120c01883e707e6128c046929325720f1416a8288a57301fc956c0f121dd4a4e15982b901c20a2407d8e12a4bb01846d48e1f01da022443c82d5051237fc10982c308c3374c0f8c0c304ba00ec92e40c188c2030407780e501e207c46c08ce51b1a417c31d92b8a4d3190c71e52319d8215046ba52078cd2197c21085610d2e38646aa8e271c5615043528c3c9b4b342482f8eb68dbf342c82f8eb88d8b39f473b8cfb0b0a481a1e2ce2719e238842c2905f1c3d07c606080ef01da0f146ce81f1219a07ac95641f1818203b40728ce701e236ac82f8da9078a48e46cd88831b66183434b8da303e20e6c1f58b871b4a117c24b8b6e83e3030407680e519ce03c46d5905f1b520f1491c8d9b110636cc30680ef1b3a02dc230910b01aa19ac32f8da30dbe0e6c6d881ed1a96042c0f892311b2e071c10882a100aa223c881835c83e3018401d82090d8a09f2060c46101ba036c34b81f10182362483386312571491673e91bd8d3e39ca8cccd751cfe042c533c39b034903060608461078a48e488581cf01ba036c030869724d207bc0f68d0f1106299c8de90672332491437d880b0dca4a4c06152458342068c085839b1abd299e441926903da07bc06081f101ba1a5c9668a67248a419c949d23523ee0e6c5c58b870c4605bc6d952459d4a369c85384ad0372462a533d2cd1106036c06e83c503e249a40f78d0f03da030453384612472442c0e780c900c21a5c06186e510161bec395878d259e4a4c83392d1021606941cd9244a5a3357c6b392a525614a4e738839b25254b368cc9269878a48e406e80db110649a468781eb25a149a644183c514ce07c493480c108c248e488581cf00c2030c96690cd03d64b12966c6e90fd21f1c372880b0f1a1cac37d910b039e1a5c96681a30342003c969839b1ce239fc83392b11ce54b4e37487e90f8e386470e8d9b1c4e38ac35285b10bae174c710843b1c494b360e780c9019e1a5c0da92cd259e4b4c7388da320ce06dc0dc8e731a5e33ec306805308da120c05552d38d2e0e6c9498b8b170e419c941c6a525054b3e6d98e7f21720e6c14581a5001a09da966ce191b36389c71586a503ee16c2965c6ed01854b1e35292a7877a0ccc12a528587364a9a87acd730b0a359a862cec10b0a42ca060c3c501ba036c34b90c503de07b468780c1237a419c318923502de43d291acd750966359a8dec1ed2509457e91c86312581343e68782bf058218c473f4d0fa4723864318927c8183030486281ed03de07c423083c52472442c0e780dd01b6018434b80c30dca202c37d872b1a1e419c318919922be067c006810b04fa44446ba515fa18a46640f7859f0736457c6d15199878a48e48cc8d9a9a1f358c70e8e71021648d2060d0c503da343c44180c121eb2c6c6d940c1878a48e40f892c114ce118488580dd019201840dc80c1095a12cc8c591bc818306e40608195032e42cc85c8d0b094e119422e828b05423ae45b7827b1bc643d439687fb0d794b068db84b31c55343e86281ef078a48e44418d0f253b49f49694d0fa18a07b44418197036a07c45338461078a48e488581cf0192033c030869701861b9440586fb0e561e34960929320ce343c6d9929d1b524a94306846b04f6120c048828b015e339a687c197036a07b45338461078a48e488581b7037205bc6878ce112ea4b32949c1b51b4e06dc0dc8d351a0225d448792931b9d4b061e292392399431686292c124ef49dc6b952c1a18a1a5c2c2928520ce4aae8de8da8a50b07c48dcd1b91b4d43161e281f124d248e412b84612216073c030869703d635741cd82bf01864314372880b0df61cac441819f001a09dc13e828b250a3a8c760906725054a1623083c52472442c0e7806101861ba43f4876f03e2299c06480db0b0a42cc35292c1077149a606e80db0d2e18c49108ea3250a4a02862c1b5078a48e40f8825703d6357415f839b08c2442c0e780610d2e030c37286e910161fa4395876f110643147518ec11b62419c0db81b91d5a350c684860d121e0a2c13d50c59aba0afc1cd86970b0a42cc35283b903ea369c83386dea1671a5c8594d5d8d2e39c473e90670b0a39ca12bd1b70b0a389a0f8d26904ae220c1e292390d2e35749678b8703e207bc70c8e7f2596183473941f18d2e35749678b8717164314441846103e209d4899c61f1709357689990c504ae4aac4418461078a48e488581cf00c24b3c6ae80c325aa108434b865f0cd215840f892c704e93576862825714ce11841e292392216))) (q (ReplayFast.packedGroup 6 0x3ac491081dd00fe01841cd86a50eda0b2c71e80ef01861ba43f4876f07a60ee23b6c01f0b0a3ac435281991c3e0e6c0ce82b301ae48840ee807f018201846ff92bd04164bd4061876d06660cec87a816302ba15340898eab030234da3b6c061077a1db43fd871f00ea091a97ac5851bfe1a941cd81dd0dd21fa43b787c7077a0ee4199833b21ea1acc2d992ef8a6a058a0ccc01f244201fc0ee819d056601842c282c91c7a03bc06888791d620b4c73986a5033249a421e917ea4d3030c37587c90fd618ba748c0ed1b51067600f85851d62067470f82c1033248840ee807f00c23a4406180ef24d13a4600f85851d62067470f82c10332030437387fb0e3e4bbc7488e72a5df1ba43f4876f1d620b040ee839b0d4a0ee43218e3d07a236a295ed2ef1d61067600f85851d6248840ee807f08c203bc0728e3d249634120ccc01f0b0a3ac491081dd00fe018475380f103320acc06186e90fd21dbc95e8e1f033a39cc16b82cd25e737fc71e92f184c21ada977d17f17394af6910807f03ba3a9c07880610566030c37188090e7a03441698879059239cc540cdff1c7a098495e41998b0a3a9c078801f1d6248840ee807f018201842308e1f0582030c37386e90ff61fa438f876f03324bb47398a8107954bb6758839b0d4a4bae75385e31b52488e2eb8b9083330b040608dff033239cc1e583c706661cb20ccc2c103ba0662230c061011221e41448dff04260b142304e9187960f1c199872d1bfe2a061aa8347150243d2396c061218e098c1308e5907b638f20cec5851d62077416085850333488c6d4401f80fe03040308697003e06740cc808b20ce131c96b84811d46389c1f98e91007a4bac75b905f1a12039493b82b3059e0b647248e0b051e082c130827700ee465439652778116131c34b9276a5d701fc03080f1095218c415982cf05b20b6c7248e0b1cfa09840ed9278833318dc0ce8ead00fe018475b80f1094e066415982cf05b20b6c7248e0b1cfa09840ed92d88333066431852e984c2344a8a4c4a700c2452248bc061084d06660ce8ead1d6e034c06684cb1d460fb49758e7d0332389c48b90b583a236c2689cd13218d245e0ce8ead01e2007c03f8061122e0ad485a4917894e4ba20ccc0c107960ccc75b80f100fe018443c82891c1608141098ddf04ba00ec03b86cf10121ad40098199032a245a975c19d019a034c25380f1003e01fc03081db03e2389c15f92e981861b8c372880910161e6c39584d70906118c242848704f63a4468491678516459a0f8c06110f20a247058213058607c46ef419d8c6e0672973c061096a456c8b752e381de039467a516f80c245ba96ec58503ba01fc03083c51c2646dc6f380e5006e12d41309278833b067416d82b301be03442c2869725ba35747398e7708fa120424183e725714b760ce82d9059e0acc06f80d10b0a077403f80610d2e4b74833847d0902120c1f992e11c06390474d8e8b04c203bc25a803d24f14b860ee807f00c203c425590f3818643cc37152df84c2435296ec0611d4e38f46ff80f10956098496cc0c30dc6202439e92bd87a60bb20cec63703394a4e34b9292833b06743184915a0ee0f6c427419d803e067448a858503ba01fc32f86690996131c74b92df0ac243d495e85410b4a178c5be49158b0a0774318807f031a034c25284c71ce63a9c70f80f110f20a246ff82131ba609748da8e3d249634146d481c9037224520cec63703394a4e045927789020094971485181120a2401192d8833b4b840ce82bf10a216140ee801f00fe018487a8ea7021603c425580c30dc61b94404880b0f361bec395819f0c623a9c07880d301b20334956929304ed06762c281dd00fe1a5c0ce92770116131c012848090a3161400f80c10d3201ac96e84c10c764b649718e1f1c7a4b9c07080851a0a0ab41478850a5cf38f470f83a70d3203f46d483e125cb34141568a51851e2942971c69701164b5423e52d98d320224142828901c2084c96c52dd80d6007c93b82bf25c218c403f85851d4e03c40ee80610956030c37387fb0f061b94405872b0df61b8c404879b00d6030406980cd09963a5c95682772526067c083800f25b71094966c53502bd4ab6102820b04a237fa949c1b50d320a2c94980a9015e015c24d52939d4e12ac34c849f1a0a02445b985a509a942de0da80cd01a606dc0dc8d37216e341293bc58503ba01fc0ce92d7252646da0cecea70956497200fc19d003e49da954d2430125441e01280e0803f18dc00f807f0d2e1a64883808b098e11f4240848307ce0fcc251808d25520acc16d86c5255a3572954d2e1220d476e14686bea20f16140ce926321e92a060ba8e58803f161434b839b259a008c00f802501ae036414492a8833b06740cb819b018201ac54091db1cfa0b6c8ee83cb06aa382c88391ab898218c2883ce6504c6030416d83cb06660f1c0308eb701e2245c8838eac922f3adc03f84a7122e389c15e91aa922f3adc253845b00fe063434c91b51c92492c684849f0392121c48b51db80fe030434c839b1c4e022443c82d5050a4b5c1448e0b1d5a081410982c31bbe00ec8ed8eb709824b6a8edc06101e2129c06186e50c62202c26586b923b63a8a540c63700d64b3496e8d5d05b603041e391dd0b0a066c03f8a8125be441e04584c701c20bf488352df9d4e) (q (ReplayFast.packedGroup 6 0x1a5c8339313244644fe0458061227d45be04580610d2e45ba3b6c0c1059639fc03f81dd0582065c3b692619cee4334317922f830a39723b6c2cb00c2030c37188090e1a1a5c83380c10eda01848bdc0c30dc620243cd86e70ff61e0c045913f8d2e136c26b85a1090610941f3847e833b077403f839b033a0b2c97f808b0d2e067406f848100620b2c15f922100c2030c89f86e90d4a1fa43b783bd0666094e0368252833b067407280f10dbe1a9403a89e2833b0afc060819d25264bf28b7c91708560f9c2d092c908fd44fe91082bf00c2030c37188090db21a6472692f101161a5c36f8eb9220f0a3c25d8df7a45e3a420ced22100c2030c37487e90ede01b496380c11cfe488403080c30dd21fa43b786e70ff61e0c37188090f3601b434b90671d4a3ae40ce92a6923700ec03b43b98132066400f83b9123637dc07780e501e21b1416692e29bef007c0cc80990772246c1e2808b0d2e037c24083f307ce0acc833922103ba01fc03080c30dc61b9c40487fb0d9e1e0c88382cd25ba4b9c3018deb00f637dc6f7803d04d601da883c01f078a01846ae913f1be5246e045869701be12041f3847d09060acc833826f2442077403f8061074e0e6c16e891b01860394078918b0dbe1a945ce860322f5246e15981dd0dd21fa43b7891b0d4a0ef45ce92e113c609143218e0292371ba43f4876f0dce1fec3c1922100c2383c752891b0b5610921dcc19901820ee407680ef01e24b8c317ce7f1b550ee604c801f0c5e0f1416086970332419c045922103ba01fc03080c30dc61b9c40487fb0db21c7c1dc92dd261a441c82f8491097611f4240848307ce45bc30192611b314c3634c92f189a2191296ec3c51ce237ec9788e388773007c910807f03ba026431783c50582018406186e70ff61c7c3c186e310121e6c34b819920ce030473f930d26260ee45ce92dd2447369c2f19222877301fc0ee82c100c2030c0cb83b926154c4e34b906701820674988ce71078e0f6c6d3930f830a395a986d1071d350ee637188090e1a03041dc876d8eda175c6d3530b818237cc1e383db26133664983c1851bdd0ee637587c90fd60b041dc530586660f2a73fc08b0d2e39fa883c2c1018201847018e770416180c1e5833304991db673883c7079a080c6d3462f803e1a5c0cc90670132077403f80c107360afc88386a5173a4a4c3b680f10c5d1db6352869901824a4c322922100c2030c37186e910121fa43cd876f0eda0ef2949c4bb25251db635286971132022c06086990eda11f424080e125264c0e1f9930181f6128a3b6c6a50d2e419c5ce922109761db430192dd1c051db63b68dfaa5bb180c8add2511b31441e88380e501e21b7a883ce0f04160afc34b808b2442018406186e30dca1b9c374880910161fec3f486cf0f361cac3c1876f04ee441c72692fb051e0fcc685849508fd441e34b90671d4a022c91080c11236067475c8e7f8976040c8838480833b01840ce491b973a0ef43b6c24513c5067604586970b56169421284d507ce120c23f4099818202640ce92391c320b5c310c3cb06aa47320cec01f01320f1491081dd00fe067431082b305a60b246ae8df31c66180c077826122ad18860ce801f01320f140cc808b031a030434b9055051200c4109848109761db439082bb058a0f1c6f58db71c060f6c9258def19da178c0e48d9904d218823b6c69701160a24018847f0906120425d8213050a0a2c833922103ba01fc030869901861b8c40486d90ed918be70186031d350f1613a8e7e833b026434b819920ce007c91081dd00fe01847158de71c320b141e2905522b606721e2c01f1c56379c16280991c32095c0cc808b0d2e037c166847d0902120c1f392b925b9067638f86ef058a03041e58333235a214c1318d5523ba385a04cc1990116007c91081dd00fe018434b8699033a037c159847d0902120c018801d07ce0fcc04c92390596095c70d8e13257200f407783c50186023437182ad10121b6404b8239123502660cc808b0d2e067406f848100620acc06b862f05920a1c04c92ff81de03c4971d2e320be390204cc28b003e197c34b819920ce022c24083f3005e11f491081dd00fe0304030866901861b8c37488090fd21b3c3b792fb0d4a4bf4268905f01320ef419984ef172216845c0815d0ac1026603f806101861b8c40486d901161a5c23e8483032e02648d88ced0c0649a297ec6990c894bee0308e0f1c9a3a5413092f9807a01da317c19901161a5c0ce80df09020f9c23e84830566007c12b8e2b257218bc07283c4833b0664045801f0d2e41540ce806d25ee12ec4aa52f7a4723884910807f03ba018493e80c30dc620243cd806d01161a5c128803125eb11fc979c48309ad415604580c101c603bc07280f1078a0a2401180e1097639049258d06833b007c1d387210d2e0664833808b2442077403f80610d32030c37188090db20674317828505120a2c0188213090211fc25d84830edb1914925876d1d2300dc04b476d99da3404675860304ba455a317c6a5003e488403f81dd074e1c8403080c30dd61f243f582571bce0ee6301862e833b022c03f80c10d2e38ac1428289051600c4109847f1bc6120c82a803b012e342a0ccc585003e48840ee807f1d6206740cc8e1f077239cc16b82cd1d224bca1dcc5850332387c0ce82b3003e) (ReplayFast.packedGroup 6 0x1204241803107e6438493b887925ae0a2414382c905161b7c8598dfb1c723a0c2568261007a462c39f92f48dbf12dc2548e950dbe4bec01e922d012d49de0458697098a03042e4847d08b646dc25484eb1c41438634b80c1098a173429a808b09020fcc1f380250062419c1d3806121c221e496b82890e420b2406186e30dce20243fd86cf0f064bec93192ff1bf5498e0308424a1c31a5c06084c50b92173c045848107ce11f4241845b00c246dc989877f0f0620243fd879b0dce13540618e21056649dc93e43d3803e03041dc90e107a6429c259914124c648d21e9d0e1058e076c00f807f0182018434b80c30dc61b9c40487fb0f361e0c1e992391c3e4bbc70e9141099235542e6854902ee3892977d23900c21a5c1f692ef26270304030869725c54bbe25f8e211c8b109429a92950b890f4e87082c703b6007c963819925de007c0ed807f07a6246e06086971bf645042648d530b9a15240bb8e0687a70224163806101861b8c404873d01821a5c1e980d701be173497f91410a923914130891b24ff49fc143491b8dce1fec38f86e310121b3c03082050426091c19d891b1a9d391672281771ab14bfe04486e70ff61c7c37188090e7a0b1c06080611c72098497a828b050e00b4102824706660cec0ae8d62a5eb0b1c17443d38112030434b828505160f4c26485cd0b922144978c5490bcd0f4e37188090e7a0b1c71c826107a60b9a977c089058e01fc0ed806101861b9c3fd871f0f06030421092f11bfe45fc71e82610492092c102801106660cec144842d1ace035c97752f180fe018406186e70ff61e0c060869707da06746f592df25cf037c971c5cd0a6a109296fc0890dc6202436780610512084c6db803b04ce01da0cec3ed0112018406186e70ff61e0c06086970c06452421685350b9a037c25f82891c82081496f4199811201fc03080c3003e030416492370b5a0a14144828b004608140cc92dd033a3a5a96ec697099217342e480e10a92040c2f3419d8dca202c35c86e310121b6403f80611b9e340401d819c833301fc03080c30dca202c35c86e310121b6496e803b25c237fc67683ed03314b86030860304ba435296ec6e510161ae437188090db201fc0308dd319d60fb401b81998332024a963c2c700fe076c03080c30dce1fec3c180c10d2e387c6f392c91c3a450426492c71aa94b2606080610d2e0fb4301842d229214d47109153897e1732870c01f077203047589153214e450487051539c56022443c8e0f074e1c840ed807f0182018434b80c30dc61b9c40487fb0d9e1e0c9498e4d04c2454c7529141099235d4963c5cd02160cec953c5352245454e1f680890182018434b842500ee14d401b803b0b9a342c6f180df22a54a4e37387fb0e3e38ac04488791c1e0e9c39080c100c2345c164825d040e0a241238023005a0ccc19d815d1ae90ee626683b924970b6431843b98d2e030426685cd0c7241541dc924b228215246d292619c4a05dc6aa524ba4463a5c25386371d35488e25784a9223718dc753505585720b0c6f543b9818213340ed807f00c2030c37387fb0f060ee482a8da51c39415634b84cd0b9a14d40ed807f228236946f380991aa9369616a863087731a5c06084cd0b9a14d4030911b24b90266085833b2245007e34b801f01320ee48338ea320aa36948838e7d216a1db6760876d058212dc03f806104161b14301922321a9441e6d2807f03b60e6c8834da581ca03c46d251079d820b0434b90671d4612dc045806101861b8c40486d9220e39249868eb720be12ec6fb8d08a20f1a5c8338ec11d4612dc160806101861b8c40486e70ff61e0c38f910700da1ba43f4876f0dca202c395879b01820b2c73f8eb72496245c1288255040a0ccc13e861f0779492e045869707ce4bd2883cec105823a8c25b80c100c2382c1058603049a22242158333067614d40b18d72a0ab007c04c8ec10d2e0ee48338ea3096e022c03f8e2710f2382c162860320aa117c73e81db220d415604c8e27077203bc82a82c91c91441e04588791c161a5c8338ea3220e455c911c2611c91441e04582c903e10ee604c83b901de392407886431d6d3a467058ec11d4620de3018b988b5b0b2492543b9803e02647608ead09660ee473e845f1c4e18342d6876d9c1602cc8668e65030a36c22d6c01f01323b0422f8e27058201fc0c686c51c92098451b86b70b5a277a362c07f0182018416683cb078e36c419983db03a220dc732445f80fe0304030808910f20b4c705828907960b1410282130666377c12e82470e461f2437590b501850ee600f80991d820ee491c92851c4d0ee600f80991d8212cc03f81db00c20b1c06186e510161cac70583b91c4e18341cd820b04f90ee604c8e0b003e3b04259807f03b6018416380c30772392413082c725b10ee604486e510161ae437188090db2026403f80610592492c14282891a120a2c1028037033b3a44049845f033306540094099803e03040cc8099077206743b680ed01ca03c436282d70c5e02ca3b6c099003e06641dc819d078a0b04045922103ba01fc030869701861b8c37388090ff61b643cd87830eda02cc7198d5d227e39dc88386c49bef0a3c6fb476d803e488403f81dd013206641dc819d078a0b0403080c30dce1fec3c186e310121e6c06082cb1cfe1db493080c11cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x191406080df032a007c25f81991cee0f1c1ed922f1b55066600f84cd097e1a643228195003e131406f80c1073a17f42c38195003e13341e281990c1a2ad22c3c39d003e131406f81950182161c2fece7307960d549554587894a01fc0ca801f099a0f140cc82c100c2066c06186e70ff61e0c37188090f361a5c1f68e44873b065400f84cd078a066416084c50992129406f807f031a030403080710c420e746ff917f1ce645741e3826307b639621cec01f099a06541e280df0182161c3068ba11732180c2fe86011be60f1c1ed8b9313be37bc134839c8c43065400f84cd078a066416084c5094a037c03f80c100c2066c06186e70ff61e0c38f930b0416180c8a4824d260a39ca0ccc01f099a12fc34c81990c890f4e15d82c51bd5066606f81950182066491c86211c3106660ca801f099a0f1426284bf094a037c069807f018201841e98b6d0db606642d68de7058a4b248e086c8833306640e88ce68db71a640468487093e1b6a5b6ce1f1ce60a1417c83c68db72dbc5b9861f16d90f4e0ca801f094a037c03f80c10336065c36d83d3033216b470c83c707b6366c0c28e168333065400f84cd078a13142528cf1033233b236dc195003e13341e284c5094a387c6ff8199858a06621e9c03707da121c04a86dd0db61fec40587830f3a1b7a0cac01f018219ac32f83a7032a038c07680ef01ca03c46ce8a5b0736339c04283d32362446c8c58da91b4e36648a0863906c6352c6d991ff867646fe3068b0ea36312fc2648e9a87a7065407680e501e2339c04280ef1b3a296c1cd80e301820f4c88d90cf20be36aa88dc06d059603821e9c01f098a0f4a867c6391b5236cc6cc860d106d09ee7538eb90c1a09ea52dcd9b0b5a339a38dcd070b5a388226cce2b0b5a342a1e9c19501e20394077801f097e1cfc7538e411a0e16b49428e2084f720dc7014195803e030434b869907a609bc1cd827b08b6419c262819509b21c6c22e8e391d7e462c925911b011a0a3c8598623055a296a75fc4ad1d17492c859471b81161a5c00f84c509020fcc8338e83018217242e7847d090609bc0c686991bf61c6c31c8e391d16462c046828f055a369c0e481b912453a2e130803d00c201dc36987fb0f3e137238dc08b0d2e131423e906708b642cc25684ef1d3513660ca801f04f613141e984b70952136492586b581161a5c262848107e60f9c01780250182172423e863909de0afc03f80c100c2380c7208e8b0416098401e80770d9e202435a871b0026431c085833302ba35aa26cc08b0d2e007c26280c10b92433c23e41958d2e007c060827b098a17242e785cd0a6a022c24083f307ce11f4241906707a60afc0ed807f00c2030c37186e710121fec36c879b0f06498c741803d032a246c22e8e3909aa462c147809688bb022c34b848107e6009423e8699059639fc98080e0832b09ec0458697003e131424083f320ce03042e4847d09060f9c2e6853507a60afc03f81db00c2030c37188090f361b9c3fd878324c63a0c01e86e510161ae436c85cf0416004c0ca84d5236109ee00f80c10d2e09ec25285cd09b2117474b91410a923afc6b3445d803e0f4c13d84d90d2e030425285c9073612cc253845d08ca2dbc8df924b219d46fe06083a70cd6197c8df8639214e222c707914106760d8c58751bf874e0304335865f223645041b191ff07c22d9288dc3a71c72369c1f090b787a22d9226cc421095e12a488d90a684f70f4c00f80c10d2e09ec26c92851d2e45042648d670b9a152475fc1771d55136613d83d3057e007c06086971112173429a8e872496246c26c80991d2e45046b34e878d2e030444485cd1d4a222c2a481771d7d136634b801f018222242e485cf0b9a14d41e982bf00fe076c03080c30dca202c39586e310121e6c1cd859f1236082c13e84630132222c26c8637150345d46b5488b9d4a45046ba409983b601fc04c488989921334752427b87a60afc03f81db00c2030c37387fb0f061b8c404879b003e030434b827b250a22242e685c90a6a173c21283e91d0e136c2238ea691130f4c15f807f03b6018406186e510161cac13d9285111201b430e839b003e1a6406f84bf255a09dc1458645019a037c036807f03b6018406186e90fd21dbc961488984f6187421083d3057e01fc0ed806101861b9c3fd871f0f061b94405872b0df60e6c06092851bfe4af48bf820b21aa0934444888b04ee09841d6828b1c7a2d8c83b8da9122e42dc007819e84f7007c540827b1d624386266924a84f70f4c15f807f03b6018406186e70ff61e0c372880b0e561bec00f80c10d2e4a94973827a950343841e982bf00fe076c03080c30dc6202439e91bf150143861e982bf00fe076c03080c30dc620243cd801f01821a5c91682cb04f63ac426686370b924a54753427b80da0f4c15f807f03b6018406186e70ff61e0c372880b0e561bec37188090f360e6c00f80c10d2e4a9487086df084a120c23184870a6a4afc448827b0b9a0a2c06684cd015a342a916d1bf0c723ac28dfc3d3057e01fc0ed806101861b9c3fd87830dca202c39586fb0dc620243cd839b003e4a9487080c100c21a5c36f842508c614d413e85cd0416133470750e18182018434b92e30e7f12fc2668eb88dbf018434b8425237e13521e9c1db003e01fc34b83d308b6022c83384c508fa) (q (ReplayFast.packedGroup 6 0x1bec0ed807f21664a4c9528e94a4b3076c252915b9c16493c7074dcf8d2e419c37487e90f8e1b94405878d03b6129400f8dcf1d2a456c927c6a5245f17542d8515b83b6129406f80d3003e01fc8ad4e958dca202c3c686fb03b6129406680d3003e01fc859929308d20e6c2418485090e068c74a8d0b036a015c055515b83e23ab49588e269d071a942da4dcf8dca202c37d86e310121e6c36781db094a35be00f807f00c2001c0078077034a068412e839b24b607dc26d4d4f803e1a5c7518dfb1d4a1a945c5839b1c3a48dc6e7825d1439296e0ed84a501be034c03f84c709963a5c6fd82c301861b8c372880910161b6437d872b0f1a27742348007254a38742d682851a020a2c04b49dd85860334069807f090612142438e831a0216b402b8e1d252e02b2211c1db00fe018400392a500ee387412e92371b9d065600f807f00c21a5c25481950c721c842118e7d1be60f140ee8603018631a437186e710121fec3cd878309b6169c3004423832a18e439084a900fe01840ed8423018524669588487122f379c2d68cec8d6f1a94634442380c212a431c86e70ff61e0c30086e510161bec37188090f36076c34b86570846022c979847c884713442f184a90846245c301915b1c15195e26885e3003e1a5c7608db32526175c48c4423803e01fc34b800f07da108c0d08da903ee3162300c421084a10ac1f383ed16da45fc75841958952007c03f80610d2e065473e8df303ba18e41e287210c06030c63486e30dce20243fd879b0f06136c2d3842a8b0f33ec2d68e18832b12a421084d100fe01840ed86390e42133c06186e510161bec2c385350c02036400f80c10329180603f81db00c2030c37487e90f8e1b9440586fb01be034c00f818d23de48c40f89237051215046a7820525c2354a2c3c6e70ff61e0c372880b0df61b8c404879b03b6034c254801f00fe018434b842508560f9c007847f034a0684241839b09aa4a4c0fb86031b31064603086e50dce202c3fd86fb0f060644212419981b206560af81db01be034c03f802d020e044c14481a503420e6c32b419183b6007c03f800f07da06941cd925c803f030400f81950322038c07680ef01ca03c46d18d9d19ce0b341e380851b560f6c25f86008323066435b81910b0e0b5c31880b283231adc52d81910d2e007c06081990b92173403882cb0b0e0f2c1aa89dd0bba35ba4eed2f11d351ade52d81910d2e007c06081990b92167c03889dd0b0e48bc35b8e9f8bba3a7c8a08d6e8d6f01fc06086971c06390474d8a8104c2419c0ec8ea709661adc8da8e20a45f161c0c88697003e03040cc85c90b9a19ac32f915d059a17741e383cb07b60d7c2aa8e9f9b4e061c74f49dd833206544ee83c4a3c718dc1e24a5b8332296c92591e30166161a8f1c1950332007c34b80c10b9a17240c88a5b24960f14256923909a214d403f82cb0b0e0f2c19983551726179c2a48e1d1ac60b048f14a5b89a2007c06081990d32296c2c3864522bb1a5c2e485cd0cd6197c16683c70796179c1ed854b06bd296e0cc89dda3ae161e0c8801f0d2e03040cc85cd032a0f4e73891410a92357c0bb8e7a8323007c34b80c1033217240ca81910b0e0f4c92580b3219e061c6d143d3832206640ca801f00fe018452d83c5096e17f41e987830ff61b9c06181d1033636746cc860304c2277252dc1990322161c8ae8a5b095e007c34b80c10b92065431880d105b639dc739922d89d611f28aec6371c060adc72050cf9cee177473d4a5b8322007c34b80c10332173429a807f00c2296c06186e30dce20243fd86cf0f0610941f3800707da2db403b8e3d04c237fa52dc19503a218c416d8da28b0f064434b801f018206642e485cf0b9a14d40ca930d08ef12a4030863105b60e7421283e707da2db4739419188421a5c00f80c1033217242e6819500fe018432f86690322117416584770c720f14853862105822e4c0618a5b1ce6161c7534b93831a07448e18da316df0d541e54a5b87da14d403086e70ff61e0c2124621a4721a5c2e485cd0cbe19a47108e190b0f17741e583550ab911de0c882cb01821a5c00f819908ba48e42e68535032a01fc2548631078a11dc7398e1f07960b046d4833306aa07448f18d6688ef01840cc801f0d2e03042e685350b92173c2548586832306640ca801f00fe03040308639078a12dc23b86210bfa1e0c3fd86e7018607440c88da91b4618be166862e832306540cc8639078a12dc03f80c108ee1884030801f0bfa1e0c3fd86e7018606440cd81d10efe202436c818d08b6433c52d808d006e025423181c912a117f625b84210d2e03042e6853500c217f41f383ed16da45fc2154b6d8d2e2ad604584808c430acc16082c50e420f1c6f38e0307b602240818601909e03822fec4b7262511de0ca81990c720f1425b8697003e03042e485cf0b9a14d403f80610bfa11dc30086030c420b0492780c28c0301840cc801f0d2e03042e685350b92173c0ca86390c020f12310c4210d2e45fc301808b0902379c01887128c0312dc1ce842a88ef12dc21086970dc61b9c40487fb0f361e0c26a84250856120c1f3847722fd17f60ca81990c720f1425b8697003e03042e485cf0b9a14d4030858787da10941ced2590efd066600f8699097e133432280c101be065400f84c92622007c26684bf0d32) (ReplayFast.packedGroup 6 0x234c3068e1691930b3406083c707b61a5c31d89151cba098c41e46c588be092c0ca82cd01820f1c1ed884f003e01fc34b863904ea3a7c3018e5d119e040c070445f8496065416680c1078e007c34b84d122ba178c22f8d991c16175c464891488bf246c1d3845f0c720f12125c24b0d8a074448d84bf1b551b1612581950c7209d416680c1078e0f6c03f86c516823a7c70184bd1bf53a7e03082c501861b9c3fd871f030a414a5a0ce57097a3972362ce9f0c72092c0ca827501820b341e58333078e0f6c03f8061058a180c5dd82630c863972125c0d3032a0b3406083c707b6213c12586c503a2246c96e8da68d8b092c0ca863904ea034c16680c1078e0f6c98482cd01820f1c1ed884f00fe018416280c30dce1fec38f905308be4b74987445f858a01fc03080c30dce1fec38f905316821b1422f8e26a0a7030416683cb06660f1c1ed80611b42098c12390c7040e496a5a0c07f00c20b14829424b832a18e413a80c1059a0f2c19983c707b601845a080bd03a236646d0860304c644541254b418c72065413a82cd01820f1c1ed8b4126113a7e0ca8d99059a03041e383db260d353e6cc84d10d2e178c70585d718be316c30f8c58968303040ca82cd07960ccc1e383db00fe018416286031776098c5a04bbba4da030a48dc1dd2169180615e90c688471a5c044928f11a508be1e28df30d2e180c46688cf18ca2e1407082c91c320bcc1388a8a832b065411786431ced08be0ca801f01821a5c335865f045e108c31c860111b2419c8a08363246a3a1c8cb833b167e188c59d48d98d2e129406085c9214e118474d46018d2e129406085c9084212dc8538eb908c3022c9164423894a1a5c31c92211d8212dc2599281252d08be0ed819500fe018411784230c721c8406186e70ff61e0c23085fd123608bc0ca842303b601fc03080c10c721c8406186e70ff61e0c23085fd0d2e17242e685350b3e01c404c8e9f1501118634b80c10b9a14d403086011d0d108e00f869701a6037c25f84c50e7e46c47018ea70c0631945c28c690c1a0eac9638bbb07a70be4142422f832a007c0608697045e18e41e98e0b1c06383c35281031716236446d80e10736491a1e9c1db00fe01840ca822f0c721c84061801f0d2e0f4c2109067084611841cd8b8725062e2a230c69720ce108403781db00fe03047038d4f236e0b242304e079d6e389c08189dc9a9f01bc00f80c10d2e1a9446d8d4f01c20b249354d4f831a040c07d871b1b56072438cc1b9255d108e0ed807f00c2030c372880b0f1a1cac37d801f0d2e3ae494990b302060e6c10592a508d2221c0d18277090602440da828b015e342a1e9c01f01821a5c94b83d30c0623345c28c6907361a9452d8e26845f076c0ca801f00fe018434b80d301be18e439080c30dc6202436c87190846353c25e8eb71c063ae43528b8b0736388438d923705120a1401b8dd7003600b4102828b04ba08bc0498315025206d409f8d3a8847076c03f806101861ba43f487c7003e108c7058e031c1e1a7e741853708a2381a211c1db00fe018406186e70ff61c7c06f80d3003e1a5c2118603170a31a41cd83b30d4a389c8a6824c8847076c03f806101860f4e00f86971d824a4c1cec39b0d462e2a0cac69f084637cc0ca80c10d2e456c2e685c90c7214d42e783d3073a1b7a8adc01f00fe132426684c51ce20f14739860307da452492c91578f02373e405878c8847108c34fc4a9095a129c31c90b28847065426880c10d2e1a7c2e685c90c721c84978842293bb022416480e088471a5c06085cd0a6a18e403f81db00c2030c37387fb0f061b7c372880b0f1a1cac37d86e310121e6c36785c90b9e37ec75284d50906108c74b8919811611f2211c01f00fe108c24392b11a0216b470e46df80c2180234fc1db032a007c03f806109921334262872101861b8c37286e71012202c3fd879b0f1a1e0c34f8dfb1bfe383c1f689190dbd1a7e03f81db00c2030c372880b0f1a1cac37d86e310121b3c26684c9098a036400f869f1d2e277421184688d3f01fc0ed806101861b9c3fd87830dca202c37d801f01821a5c34f839b034a2e14083800f0216180c21292cd1ae91a7e03f81db00c2030c37387fb0f064a4c9638603246e455c8a4825d1ba5065600f807f00c21a5c0ca8d6f0d3e39f473881dd20ce39cc31c8721078a030c372880b0f1a373c92c4d6f8d2e12ac25383168d3f076c34f8195003e01fc06080610c721c8406186e90fd21f1c94b915b00fe076c03080c30d2e419c372880b0f1a007c03f8d6f24ba0e6c5c586572562498a92ec69720ce01bc37487e90f8e1b94405878d03b6007c03f80c12526497435285b10ba2296c8db8e2508d210d42428e1a9adf1b9440586fb0dc620243cd86cf03b635ba94bc6971d463a943528b8b11b20e6c70e8a5b8592296a94ac06101861b8c40486cf00ee001486a4a5b81120a1417d80e08d3f065400f807f00c21a5c06980df094a296c73e8e7103ba419c2658e730e420f1406186e30dca202440586d90f1a496400392950d3e386294ac5ad050a33ec1458487012d496695884691c32121c2d68cfa9b9f1a5c8338e7307d610dc7364a5b894a065400f807f00c2076c52d872101861ba43f487c71a9e373c92c52638d4a3ab292ecead1c4e11a42d684871a113a56372880b0e56))) (q (ReplayFast.packedGroup 6 0xfb401d825d00ee1b3c404877f084a14d42a0815f1ab12d0606f80d301820f1c1e6839d050a0a2c03080c30dce1fec38f912d0182037c1e5833301a637ac4a4825d22710e760308e131bce0adc130927083e3133406f80d3032a007c03f8697073a382c7248e7d04c207c4713845d873627621cec0df01a6065403f806108ba0e74144821311b637cc7198dc7056e098401d927891b7065403f806120aa030c37188090caf1e6c2ea84da88bb131c06680d3032a01fc030928d01861b8c404879b09b6135c1da84831be639cc7198487090a09848608cfb22ce39b21cec4c7032a007c03f80c100c2384c70c82b901861b940c8880b0a6a150437d81991aa9065600f80c10d2e0654036923905960e7425286571682457c3188b93078a12cc22e810301c2236c31188d29727488400f80c10d2e299c1cd88d9110e4b725a0c657094a0b2c21084af08ba39fc31d90a688bb11747534657894a12a425684a71d150e760ca82cb01822e4c32b8195059648e4036801f031a030434b839d16820f2c1aa8e870c6209d48e68d0f020639fc070808511a6072430688211b5206e46824e879a1e12f48dc4d0f9b5605bc6b54b41873a195c0ca82cb247201b400f80c112aa18c47438d0f168242d2743ce77078a040c73f8e8701c12d0634b8b40a16b1a5c7158e191c421a9408188db01c125568d886210c4a1db44aa891514cd255673b84bd1ce1245634b839b0d4a2e2a3b6c6211d7212f475246259c4212f470e46218982132c74d439d8cae06541659239003e01fc060869708420e741d383cb06660d5448a863904ea42d408586250eda173431085350582448a48ac39d032a030416583cb06aa0ccc32b9239003e01fc030891504ea42d4312876d097e13147108ea705822552312c4210cbe19a42cf85610c4942d61ce819501820b2c1e583550cae48e400f807f00c235ac6aa8e7f0582359c4aac0c32142373c372462580fe1a5c0858541187230f43129122922b108403f86970cbe19a426684c1119e178c2b08e211ad63a540858541187209cc891439d8cae06541659239003e01fc0608061073a18e494e80c30dca202c3c690b5122a06541658657073a18e4036801f01821a5c4aa8b4187362e2c44386a501c2040c75c439d8cae065491c807f00c20e74467929d01862d0473b84bf1cf92d06372880b0f1a195c46781952472007c03f8b41220e12fc262873f21423a9a467c4cd09823ada1cec657032a0b2c91c801f00fe030403088cf253a030c372880b0f1a0e7485ace191cee0f1473f90a11ce50e7600f8697073a255632b8195247249aa467c697098239dc1ce8e208caf065416580c11726195c0ca80c1059642d232bc8cf032a0b2c036801f01821a5c4aa86572496343c1e28e7d1ce2419c96e8e87884639ca687c2cb247201b400f80c10d2e299c2e68e8708ba343c1cd8b87110e183496e8e969a1f38742aa854924c1299e34b8ea31c4e3b04833839b243a3ab232bc07f00c2233c0ca82cb12aa343c0619239003e1a5c31c86571c320f1473890672379255646781952472007c03f80c100c2255431c929d01861b94405878d122a38641e290a108ba39ca48ac6e70ff61e0c372880b0f1a1bec0ca9239003e01fc06080610d2e441c2e6853508ba109448a800f14cd441e00f807f1d82389c88390a11d5925564678195059648e4036801f00fe018434b8639253a030c372880b0f1a195c70c83c5214239cc04589548caf1ba43f487c70b3e065491c801f0d2e195c3528b8b0b620e6c2eb8d9a919f065416580c1119e42d61e590cd06aa4b1272bc4cb1ac605d472b50a187da4ac274fc425001e0fb40aa8d668edb1db47134e958d2e2e2c5c185a716f5233e4678e9503b6117c2648e709d2b233c0ca92390c72007c34b8e951c3239c41e290670992491274ac195247218e494e807f00c2030c37487e90f8e233c00f86971d2a493c72c8e5d87362e1c8998b8a9cb3389c2648e1c919f065416580c1119e2e4e0ed8b92919f065491c8639253a007c03f80610186233c372880b0f1a396473e83c5098a39cc1f692589cb3065491c8639253a01fc03080c30dd21fa43b786e510161cac37d88cf019a0b2c036801f16820e6c0d2800d04ee0a2c9614b41a472389c26289158dce1fec3c186e310121e6c91c92ef1c3d233e31c8195059601b400f807f00c2030c37186e710121fec3678783122a0f145a088cf1ca209441088dc7007609a403b4b418b3e108434b865f0cd215846af8541187210ac30f8c3c922b01fc26884210b3e133c0668195059601b485084d1032a0b2c97b48cf85962326036834d04a91b167388e1d073a3a8a22fc1db03ba39f2125c4d10bae178c12543b5803e1a5c0c8839b0b4e2e2a125c6971706317c62d8273076a38620cac0c10cd6197c0ca82cd078e0f2c1ed835f0496117c31c82cd04ea488425b84b322ea39fc85391411d59117e25284d1095245746b7424b832a0b3406083c707b6213c00f86970496117c3628e03020639fc31d80e11bfe09d404488d30c1a379a362c45f0496065416680c1078e0f6c427865f0cd60f2c1af801f0d2e232413a86c503a2246c6d585cd0aaa040c6d380e10c06233a362c195003e092c22f88c904ea0b3406083c707b6213c03f86970d8a3a7c72b8e5d20ce040c72c80e10112) (q (ReplayFast.packedGroup 6 0x1a5c130869f011217f41398a1d0d8b1a5c30f8b8707560bb2139c1f104c201fc03080c30dc6202436790b304e601da34fc3b5022207c40ca801f0d2e38ac8db845b258e299c35283e12542366a2fec08901861b8c404873d17764354199820525160a1c14582e6876b0e7403f806102221c8406186e70ff61c7c372880b0e561bec37188090d9e07c40ca92fd076a17f41cd8df3078a0984301914a8bfb065400f807f0d2e2e1c5c58887034a068c5c2800d021206d430f82771a8a4bec145828f00b6342c23bc0fd01510ed60888721073a07c403f8061076a37cc70c83c504c2022430190d508bb0814143828b21810ed600f819502224bf41ce807f00c21c8406186e90fd21f1c37387fb0f0607c41da8e0f1bce11742fe869f1c15117606f92de876b007c088839d00fe018439080c30dce1fec38f86e310121cf40f88261076a022486082ed05164a2c1438333040a091a1dac4210d2e38ac8d68603170a0ecc634439d83b607446d14111822218dc0f880bb003e1a5c70184771ced044631b81f10176380c7108e770586022416a8289050a076c102828b022107c605d8195003e39040f883b5073a02cc6f58e4d0d2e1a643018c65170a285c12e845d04de18341388e3d1516417c156445d9c260b4c4a441f18176065472081f1073b10f471c41f1832a38cc0ed807f00c20ed472682c701861b9c3fd87830176007c0f89239073a384a0f8ce4d1c8207c425f85fc876b065405d86371c8102ee0ca801f01821a5c335865f0176129425484ad094e35bc8598ebf23ae0ed422e9067228239cc6ff86c50771117625684a9094e42cc6b7801f0d2e37ec7388e9704c24b5c22e92768d8b0d8c6b3839b06762c2223bc26108b90ed634b9108817713440ca86990176191203dc26b04c201ec6f7427380fe018406186e510161e3437d801f006a001c0018005006e11a40d081111a16120c0da828b0161044603f806101861b9c3fd871f003e0984861824706664a2a05dc0bb0182044416d83cb04e6492c1a383551cad09ce0ca827323ae030416d83cb066601fc03084cd099637ec7518261056e07748da80c323523872139ce390996475a088c0bb003e1a5c08892392496133426586c4822302ec1da80c10d2e11dc08881db03b2117c73891351abd044605d83b508ee007c03f80610d2e04447388df320ce369413082b71ce6386406186e5101618c437d878d01a2032c860828b051e0a3467d8dc700aa02b40548483036a11b413881a2822302ec1da861d003e01fc03086970572030c372880b0df609cc1cd8b8717160694088810f170a17bc34186058c0a183e94c87da84e702ec1da82b904e611de00f807f00c2034c06f84cd0996117c6fd8e710586098406186e30dce20243fd873d0e3e4304176828b25160a1419990c71c390ed630e8195003e01fc03086971c6638e40ed90670996369471e924b1c2648ec82a8b871716030c3078b850dca1a0c40586050df61f6c0d2880d0222043c4fb40bb89a2065434c80bb0c8907c634b8e331bd6393472481918d4a180c63440bb8322475c0c8924b01821a5c05d81db08be17342e485350b9e11da05dc191032a01fc060806103e24a3406186e30dca1b9c404880b0ff61b3c37d87830e3e0e7405d839b1be6098486380770666001c318842501ae14d40a981631abd02ee00f807f00c21a5c0d2800300ee02ec5c4439d80fe01840ca928d01861b9c3fd87830dca202c37d826f003e030434b923b110a0694083800f021610949668d5883e306540f8839d20aa0adc6f9439d83e20644139cda500fe018406186e70ff61c7c372880b0df61b8c404873d0d9e007c6f38e1904c201dc0018005034a091c1d482ec83e306547198e1325ae0ee446d8e48832313440ca86990c8a07c406f80c1099a064422f8b6f222d064626384cd03e248e406f8421032a007c06080610d2e197c3348191078e0f2c1e68333068e0d542b0839d0da60ad41da8c3904e62dea369c19500fe018406186e70ff61e0c3778e9f076a1b4c73281751ae51b4e36992ba876b39242a08d58873b10847138e1f1aaa0fb442985410dea1e242124191898e13340f880cd01be03640698195003e01fc0308191251a030c37186e51012202c3cd86fb257e136c26b8483073a3ab473e8487073634240d181b501550e762e883b51cf639cc242844b1cd9064626384cd03e248e40ca801f00fe018470c8e271c26387c15c83ed01861b940c8880b0a6e1e347128469090a112c70d41f189a2065434c864501be06540608061099a07c405e81dd08be382c72483c7079609841e6833305de344c71342ef81be034c1448285040a0a2c87e41f1899a037c0ca807f018201840f883cb06660bbc7058e4904c20adc06191a916810bbe0ca82ef04de0e74396d125057a37aa1cec2ef0182037c0f883cb06660f1c1e684c7032a01fc03080c30dce1fec3c1871f073a1b4c3968dfe8da701fc03080c30dce1fec3c186e510161e3437188090f36007c1f6846f084a14d4896827109b6173c74a439d8182037c1e5833301a601846f58e3d22720fb413184251c5e15048ee8d5885df037c06081f1078e0f3426380d3032a01fc030839d05120a14016821305162d045c982b71b6e00ec13380770da61fec3a082ee9727037c06c8195018201846f58e3d1292) (ReplayFast.packedGroup 6 0x5a469b478f99f219ac32f83630842037c0698697018206cc016828924fa045401780f109a212940068061016e133c23f848310a61e3c903808121e5214e6b981691a851e3e93e80f100c21e3c428808122f5214671586031bcd1e3e93e80f100c21fc4040878e8fe338ac6f38d550d4a0cec5a846b781e2129400685a300c2364c16386b72472442c84e84c5016e364406186a50dc61b9c37488090ff61fa43cd87830f8e44fc91746b7801a364c16380f1094a168c34b8d7d0c06214484e84c51b221fc435b4851801a018491b85ad1af6339412e91608fe300346c98d7d0c06108416380f109a2129403080b7099e364435288f90f1f030c37186e710121fec3cd878322dd1c6e1618de68d8b021c87481b30042045436280e08deb03b40788daa8da705a469d407b801a133405b84c7094a034c060869700f6362c7568dff19f206cc6b3810706764812362c0fb039918860b48d228c1710941dad0f10d9d090600680c10d2e362470e913b036501ee00685a308c601ea05bc1df03c635cc67c8d9080f7020c03090f2803f018404186c92291003600680ed01de367403d800d01e2039407680b9016e038c00f807f01820b3431783c7079636ac6d48ce707b602142d6884f1b4203846cd84bd0982369c13a90a10f1e1fec38f90531b320d5494441959be60f1434b8e710223180c632407b801a03bc076807b1b3902ee34b8603119a31a43528e0680f7007c00680ef01ca03c403d86430d2e390473b8eb91cba1c6a03dc111098218ec00680ef01821a5c00f80f100f602ec7194111801a03c407280ef003e1a5c7208e770e3602ee1cd89d900ea003600f8195001a090405d827501660ee48cb8261076902ee31b8195017600341208111094a02fc00f807f0d2e39049258e0304c22a344ec82711431044630e83a7094a030403d91e3022109060068195003e1a5c120860b077218841cd8b871716188c1f08db30d6b0f445ae4621801a182c91080bb0d2e47dc1e28e7d20ce12dc46c460b8c6e090400684a50176007c06086970cd6197c73b924b0736380c3058e9b20ce3a9c2588a8122ea0cec1b18b088c170034252924b017612bc25a8ea70d6a3ada23bd28b1629090600680bb032a007c06086970cd6197c12092210772108c25b84b32582022443c831711b20f8458d906722820d8c739846d87a22c5218bc697062d108e34b83c51c56022443c8e0f07c236cc13083d113d50ee68958e4c848300340f88e19048246dc22d84b10772389a120c4b5244649dc71341f1894a369203dce411c260b54428400d832a007c0f8800d048209d4059807b076b1a5c50e8a190c3e285a177c06104c20bba088ce2105a60442120c00d03e202ec06082db0796090415a83b50c6e0ccc03f8e0306aa492c6b58621119e042c0ec9204876b07c412082b5018200341cec2db07960ccc1e383cd04e701849744241801a0b6c0f880bb0c6e044606083cb06660f1c1e680611c42022443c90d10512380c145820504c20adc87e400d83e202ec0ca801f00fe03040308697073a044491c91bb01861b9440586fb0e561e341398241076a003473b83c51ce2419c73984230c1a4ac4236800f0022120c0d08279036a0a2c1478cfb01fa02ba006c95523760e7403f869707362e1c44381a503464bf40068109021606d413b828b051e0a348c5847725a224543068a6722823a5a1dac24104e602ec1ce807f00c207c40ca8111247246ec06186e510161e3437188090db2007c34b83b51cee0f148508e730116417c25d8df719f50ed61208273073a01fc03081f1032a044491c91bb01861b9c3fd87830dca202c3c6872b0df6007c060869707362e1c5c58887034a068c007800d021206d413b828b051e0a3497e83b508ee245430f9107085a14d42e644779a8a342c6f1805908ed0ed634b801f0736221c5c5807f019a12fc25d910725661a940548d4500b2378a120c0bb073a01fc03081f1032a044491c91bb01861b8c404873d1c420ed4120843d1c390ed670c91bb1c2e0f3c13582ec8483090408892391c3209cc1ce81f1032a46ec00f80c1076a17f694583e116290ed691c807f0d2e0ccc1a692071aaa173408592a68483044491c80bb1c4238641398e2b073a01fc03081f1032a46ec06186e90fd21f1c3b786e510161e3437d86e310121cf4120801f031a1a5c25f84bb23de441c70f814b1d061a9429f853d171631b42d883990c16194c3f886b3101a0bb41dd875704d60d0a139c0bb073a01fc03081f1032a044491c91bb01861b94405872b0df60b6413983b5235639da1dac0bb003e01fc34b839b110e06940d1800d021206d413b828b051e0a3431b8d3b1a0e375c9258059019a02a2139c2d9247246ac710411181760e740f8801f00fe018434b81110e42030c37186e50dce202440587fb0e7a1bec395878d0e3e0ed413985fd1cee39c41e290671ce64ac41f584331cd917f600f80bb04de2554390839d00fe1a5c1cd8b87034a003413b828f231617f434fd19b1c1d17f61ce807f003e0e6c0d281070d2e22145c580c100c20984863914b06661b140ae919884e70ed405d839d00fe0184088872101861b8c40486cf03e209cc73b8e711be6098421992f91cd909ce1da80bb04e637ec21e8e0284e70ed41ce807f00c2044439080c30dc6202439e81f1003e)))) (q (q (ReplayFast.packedGroup 6 0x48e435b8697010e03040d9811519f2221403d819d24721adc34b8087018206cc08a8cf9001a168c91c8620833b067403d801f0e42117467c877f003e01ec0ce872108ba1a5c04380c10366045467c888500f61c8400f819d08ba00342d1833d04de0ce41dc84b308ca108a19cd1f10d2e021c06081b3022a1db467c86df0dea020c19c46dfa4a6356219ec6df0679117600680c11b261adc6c08d8b1b1235f404184b308ba077c05b91411a8d117613080ef0112003403080c30dc61b9c40487fb0d9e1cf438f88871a8e0cec22e8246910f09840778089110e00b493f4887818201bc030815d0666091c0028076833b01ec0ce92390d6e1a5c04380c10366045467c89488c431fc4310860d11991fc64438d748f1f38f4709860d1c99067600f807b0e421b4c0ce43398516098403090c0833b1084853800d1b261adc6c58d7d033a07546bc419d8c06020c0068d8104c203bc0ce8d910d4a28ca03dc07b249601ec34b80c10fe217342e4801f06721e3c0438cf9036604544ec8549119f13d42f34853867605523f8c01f00f60ce43c7808719f2030434b81b30042045401789d90cbe19a490c478fa0aa003406086971b1636246be878f0b9a15542a491de8f1f00340418d8104c203bc03080b71b2239a496c43398da60ce23bfc1df03aa352a3b6c0ed01de367237acd5302d2347a369c0c123c90ce603d800d1b16492c00f800d1b02030434b83390b9a1724369857d1b1d1b4e00681871af10ce60068d7d04c218c416a8d7f041612bc04182b901de168c0308697016e030c37186e710121fec39e879b0e3e18dc17482ed048e363413883ad09ae118c5c5407b803e030434b80d309960ce467c81b3022a276400f80df01a61a5c0608339036600b406c825100f517f694691bb1c2501ee06986970182007c19c81b3022a33e4260807b08fb1b4c6b5407b803e415426086f501be034c34b80c1067206cc016828919f2045446c80810cd6197c1b1807b0bf90ce600684cd016e130437a84a500c236046c58d8d1b220ae404180c30dc620243cd92511af1007e00680c10d2e007c6c29215010e09060d9811502d234ba00fc63901821a5c34c8241003e48e416586c5142e1adc268808b08fa1204981911a803f090400680c10d2e007c19c808b20ce12046c4802f03650ce600f8639048200342d180c10d2e0ce40438cf903661b1408a82c9119e236c70f86df8d2e021c06081b3022a33e400685a30c1a236219ec697010e03040d9811519f2233a19cc00d0182362435b806f14b5007e31c87210482003406080610d2e007c2e685350dbe116c045847d0902120c018802f07ce0fcc84d8d871b2635f4366803d096e10b43bf87810f0e202440587c90eee1ae4391840d08161c4c00685a30bda01848858d7f0416452c8d7801304ba0cf419c850322e11b7e12086970182007c2e685350c721c848f28421214e00340308d931afa362c35b860307da48dc2168d7b0f0e081c12e87c90e46092200fc6390e42090400680c100c21a5c05b801f08b6022c240802f07ce426c6c98d910d9a12dc352842711f21e0c3fd86e70186039437a905f19c9007e32f863908421c84120800d0b4603043358669214e007c36f8cf90d8a0d8c2b082c90f1e02043b6860d22fe3ab46b386a50fe11db634b8087018206cc0838cf9001a02dc6ba92311c1e0cec89180ed1b651b7e00680c11b1a364c6be8d910d6e040c352860301120b2447b80e0803f18e421090a7001a02dc39082410b46030403086970cd6197c078801f010e33e40d986c506c60454164878f10a6020406186e70ff61e0c36f88cf0a82444200fc0f10842429c0068d931afa362c301801e8d8b1a5c36246b7801a4ada120c639001a168c060869701be09044fb80b70d6e48e493e8a8b0eda18943068a671d2e12f47534a8b81be036431c9239142e33e434b80d3018206cc016810713ee129421091d30666133c73f86f51d6e35ac71085410102448a267c643099d285e00685a3018236346c98e7f21391ade006824113ee037c069863901821a5c35b8a1719f206cc016811505122524533d0671cfe3a6a50bcd8d097a36224fbc0df01a600342d180c10d2e12fc39f84c51b1a3a9c0d9860d005a0a2471046b78cbe18e4210824101be003406086690d6e39fc75c8d8d1c063adc3018cf90d4a35ac2b087f18a82313a35bc00d016e18e439080df01a6030434b86b719f206cc0168115051225223c7ce2710a21fc235bc4a501be034c00685a31b2635f46c5909d010648dc2d682891af6339410280e525c1090606f80d901a618e400680c10d2e1adc12080b713ee48e493e878f036600b412849f7801a1adc12080b70c721c844fb424181be0364069800d0b46030444492dd098a09043068e9693ef037c06980c10d2e1e3c67c81b3005a0454144894920ce27666b181691a69252600685a311b2233c46dc60d1109236603891a48f1f03c425280df01a600342d180610d2e36246c99067213a362c91b85ad050a020c6bd8ce50516030c01d848722d2025a35bc0df01b2034c31c80c10d2e1adc0d9802d04a21a7e06f80d30d2e03040d9802d0512045467c800d0b461e3c262869f03be35d46b388878c1a355234fd27d001a168c44388510d3e180c467cd75119b05a46a2488781e2129400f88859ace) (q (ReplayFast.packedGroup 6 0x11761cd869708ba2e1c584860d08fa383a22ec39b04ae117423e8481a50a383a23ec33b1ac635d43f8883688bb1a64587831788c62c1c227849a84af00346578c9f23fe336a0ccc639021219ac32f800306c600346598e191bce3554715833b003e10840cc843f0d2e13242e68549045f179c2e441998d2e389c12b86a5167d007e7158e1d10a21a845a84003803e18e40848003045e45042108199062e39cc6ae83c50c1a108e21f8e7d1b461a5c2f18e770673175c62d4317a2821084084839b06724a1418b86a5087e4baa19cd1410842431421f819d833a3b02117c19901fe01ac19c8e731be639c41e2822f0c0618341cecb99032e26548b1807886731a5c1cd83391d624af43528ead0b9217342a588ce86731a5c17785c90b9a152c32185e685df0e6c177860d17421a9474842ef9d821614321819d8bc6067475c4109a56a215a001c01f0c7209048a080031ce63ac41cd86a12579000e31c910b003e06641209141229e12fc2cf84a500f6000c6f98e71017e0f141f686030186189c3734003a29e1294066814b0d2e0e6c0848003170e18346d980f501861b9440586fb0e564b3c0d1410984f62a02001c39b229e4a1425280cd00d6383c6d9820b01ea030c372880b0df61cac13b827d0516118c85c819f000604248b58d451a16014c86e4241899e108425e82411ce64bb475642418bc6090473e92851d81090634b858512aa06746d183c50bae183462d419d8d2e0e6c48a8b830bae36ca0ccc00d0d2e32bc65f8ccb19b60e6c3068b870b8e450441b8cc681833a9c07a8da8817f39dc07a8da2817b003465380f5199d02d67158e1d10a248f200fce1f0c7238ac2598de700ca003465980ff1afe01ac03d910b1b36007c05a80c30177039c4188cf0816b38ac2598de700ca1a5c37387fb0f0602d48a085cd1c3a14d41f68851085902d637487e90f8e366c71584b31bce386471386a50b0a16c42eb80bb25a5007e6cd8e1f1c5612cc6f3806500f6007c06180f51c42189425f8851247a389a00fce2b0966379c03286e70ff61e0c00f8e5907da2144213401f8dd21fa43e386e510161bec2598e190d4a161400f85b48167012c86e407b80f60afc15e8df280f71c6c70c401f8a6a0662006c0c1003e067400682d707960d5403d80b323860ce426286c4816701ec00680b3003d01ee00f800d01820b5c1e58347078e0f9403d801f001a030416b83cb06aa48e4362845d0672133413a407b803e003406082d707960d5491c819d2232438435b400d81821a5c120808b001a06cc0178481098a0ce2006c241011601ec0ce80b5017a007c00680c10d2e35f46c080bf1afe0b4c1e383cb05120f34199803105de120205fc07b001a36046be82610d2e09048338d8908b6067405f80b5017a007c030839d04ea1b3488a914a873b067405a80bd003e03041ce4241803e030434b8241010e06cc0169137048233e400f842304ea11760ce800d0b46470430691c88847007c19c833d899a475a19cccf9033a0ce40b781e11b610ce66a581d71ae5090603d819d016a02f400f800d018201846be8d8104c2090404490d105a60a2414583c7079608148824241801a067405a80bd003e030435b839d1afd02ce19e80b2833b1b4c0608241003e108c19c819c8847007c06080ed01e218bc3b6419d8da6090403d869720ce007c00680611afa36246c08261056e067413a84b70c06418c42191b48483007c120842323aa007c06082d707960d1c22e81752465117600f80c105ae0f2c1aa8347001a48440bf920e8847007c12080c106730b5c1e58355068e00346c181751a8d090600f866b0cbe090419c8cf90eda08fe904823f07b60d7a19cc0ed001a35e2120c01f01821a5c335865f04820acc1e383cb0672021c67c81b306be00b41ed82890e5a473219cc01f01820acc1e3800d1afa0adc8e28d8084831b4c03d801f074e00346c08d8b1afa090425984a723c63632120c261001a362c041801f0182018406191b50dce1adc6bf87fb05b61c7c8bc83ca80f7007c00680c10cd6197c16683c707960f6c1af814b19f245dc907401f801a007c90a8d850d2e021c0608240803f007c006807b067201b491c85fd067a108c0ea877f19f235e2211c69720ce022c00680c10d3211746c481b3005e108c240445d8d2e022c06080610c1611740d9876d005e0454240847f094a12ec262848308fa030c0408d551182389a23ec6e310121e6c26b847c88bb003406080610d2e36046a3910b1b2603bc25b80c30dce1fec3c1845d16da0f9c21285350a8217346c8460b801a03040308cf91b02442c6c980ef096e030c37387fb0f0611745b6802f07ce4b6a22ec699084712ec322433d898e492a19cc69700f6419c00f800d0182018419c80b5017e02dc26285cd16da1dfc29a83e707e633e46c38d811b1235f401e82610c1601da19cc69700f6419c045800d01820ce46c48cf9036604544ec4339803e01ec82a819d0d2e419c04580c10cd6197c334833919f206cc1b1802f09021a7c25d84c51ad6380c75c8eb70ac20cec3528541166d0ce682a819d08b600340308d931b0235f436684b701de098494a9115001209220cec69720ce00340608061098e4b5c5b6802f07e6426c6c38d811b1235f4885803d01de098403b86cf10121b8c06184a90c6e363203dc07b033a) (ReplayFast.packedGroup 6 0x32ca240c06503b601fc34c82ad0392161c1cd820b0b6a12043058ce7051e03a452b827708ca4602305c60b0736120434c83d116ca118c5ac84490941182e0068ca714a2325a2dac39b00ca01fc0068697196e367467a80690202039c0dc892312a22534148846308ca45ac01f912e8b0f076c03f86971c2633c46cd81b901d20f4426cc20312be256c38884652201133e37480c288fb000c1f0819f0322090634c82ad039209041cd847d090216146d88a511a11120634b8b5d14a60f441478ce688fb1a5c6ce8cf51c9206e42c2894c84831a5c7098cf11b36389c0dc83d10b0a256a0cfc00d0d2e32cc65b8ca70b8e0e6c35a401f803e379c1cd80031bd61a5c1f08d9907a22d742c282411c150646025806921b9007e001801f20aa1a5c1f08191033e090626685c90b9a07ee2be85e6833f03e403281db00fe07ec1cd820b08fa1b9440586fb0e5609dc1459165048206d40d1819f021643d223ec2ef1c8236ac75b80f321ed0bbe25380c301ee03d46ce4241809603e404280690cbe1a643349165015a071c24d8113089a10e487f41fb8bc61a5c7098d9b1c4e38841e885850bae2ee20c8c00307c21a5c335865f0d32127c0e48191099a023e2e485cd0bce152c1b1808e83231a6415686970bc606441cd82ef0b0a25345b58b8316ba294c04881fb19cd06462f18e1319e2366c7138e21090e0f442eb8ba4803f41540ed807f001a32bc6678cb3196e019407b84a701861ba43f4876f0736076c0068697194e06441e884cd0b92173493985e70676152c64f40038006033c06d81cf003e36146c58d7d0106019416182410212364c91b85ad050a12cc6bd8ce50516010423e807b01ce35e223ec00d194612242438d8708923632120c2df1a7d007e120801f001a110c65f44679cee39cc34c8cfb093e072424381b912d50c5e02790688483007c00682410886332a120c6390e42007c335865f062e0d8c12092370b5a0724221807f001a1a5c6578c9f19b6329c6558c9700ca0cec25980410372039c4a1916b08c62502120c66b0cbe0c5c1b186390482007a211c8ff106909062218240862f18e400f800303da0c5c21f83d3801a336c2e38cd7194e245465985ad03920e7638c8c96862f000c0f68639003e110c18b419d8b0a24540ce43178bc6003434b8cdb0b8e335c6678ca7032b1a942eb8c5e811f1a6424f81c9062e0e6c047839d0676380c6cc819519d90e766a58d6b032a338218bce211b36379c6788d55090e06e419d893e85df34246d88eb7032b06e4243894a8323178c00686970b8e335c6678ca7016b175c5c1408f8d2e2c3c5848463160d007e03f8003039e453c31c90a70e42007c7398df3078a39c490083ed0c06023c6af810b016a183470c8587246e371c02080130d72202c37287810186450c07392a2816b37cc31c83c51ce2180c0068cbf032a2e640cb899511fe071a047cdf30c720f1473886030d2e052c9128da30b0a06543068e190b0e16b40dc81c912fd007e321865f000618e406d80cf0cd6007c6ff8eb122fe023c1b18d6706762c345a8839b0756387c1e98b18811f3a9c0f68da90bc63ab42eb86a518f5007e31c87210cbe19ac05a8363011e02342d68191003e0bbc942891685df0cec23e839b1aa9007e00f8257873646fa120c00d19660e6c12b4191801a1a5c34c8cdb1c1e35d492a833b161e0c5c584408fa14e453c34c849f0392023c0c88e0319da366424386db037224fc1d9896e83231a6424f848108ce108a047ce0f1aea3ae4685808f0676121c1cd8b06816b000c31c80db019e07b40c882ef073a02d4713408f80fe3ae426c8d171b66121c075804122d5000e001800d099e328a001c003001a133c65f400380fe18e4001808905920a240118285051616b491b81db0482168c267800d011e332a2d1c103097a0382267c00301120b241cec39d0511023e0068cdb096632bc032808e89031a6424f833b1ad633846b184870db6180c1d98bfe88471a5c2118b3888cf180c74d8d01090e2c8c30f8b2688472d342318b20848301fc0ed8639214e453c001808905920a240118285051616b491b842308ba0e74120445d820612fc07044238c72000c04482c9051206441cec0ff033506460068697195e336c66385c70322335a120c00d011e332a0cdc0230333006c03c408f801a32bc6678cab192e0b0c020848701d601ee92180968007000c31c810903b6076422f8e731be638641e28d5f2282183473881950c06066c5cc4003a216003434b80030c7204240cc839d00f632fc73983c50c1a023c0aa85c90b9a152421f85e682ab003465f84211aba108a047c4c9048101ee335865f06c601ec34b839b011e37fc6b38eb100ca082c085833b16262c3c352861f1d5a093426485cd0e4614d43e486f302a9023e335865f06c601ec210839b04ae03fc047848106764a146ba408f87361a5c437887116122c3c23285850fe21834233810b1c1e3b04444820b0b9a14d404c81550de21bbc3f487fb0d821cbc37e801304ee067c01a808f051606d40548d0a873b066431c8109001a117465f8e731be639c41e2806901fe180c306839d0329117632f863903320424335800306c60e6c22e8dff1ace3ac48bf833b161911760cc8639021219ac32f800306c60bbc26784bf08b9133e34b865f0cd217242e6857d0ab9))) (q (ReplayFast.packedGroup 6 0xf846bc808f04ee095c97e427b83da450213bcd851afa215c335865f04ee12bc2328d8908da0d8c441914084ef020c07981d500ca030c37487e90ede1b8c404873d07a2499488e828b04ee35fc044904c84ef215c13883b7048a2d8a047c003003e36141f08d811af20f440478257801a1154651408f9b2235e40068ca300d2362c42b86970d3236342f185d71772118c5d280b3093d007e00f80031ce6023c00686c7197d023e7198da301e607441f08df3056e019403f808f1ca20f5c12f82571cfa09ec17780c3095e39c4266888304ed0bbe07982b724dd09ee7198da301e649bc177425780fe1a5c2588585218622745ae8bbd051609c48268e18811f003465f808f08aa095a13bc6970b92450486781731abd095e26683e110e61a5c335865f0b9217342f3854b06c60e52047c6371b4638cc73e858507c21a5c73b85e30bae0f645dc401f803e000c82a81db00fe19ac32f83e1011e033c06d82571bfe38f47588da900ca0f44079827b1d5a07b41b18d6724060cec5828b1f0736188c70f929f2239095e04780db019e000c1f0801f0cd6197c1ce81ed06c6095c142862f053e0ee46cc8d9d1b66352c6cb833b04b2271c13b43b9851619ac32f836308ee41540ed807f07720f44079920308ca0f546a9806322390f56032911c877319ac32f83631bd6393485d83d504ed095e335865f06c60f8482a83b908fa36646cd8db31a960cec12b447d88ee076c03f83d101e6480c23287f100c6030c37487e90ede11f430686b71bcd11f60ed8e0f1c560cec93943b98f1e48ec6df439d80060f8400f847d073a37ac6ce83b91c9a3924032848081331834760408f80060f8400f905503b601fc0068697011e332c6ff8e3d1d6236a403283d101e60264044827b1d5a136404685b50b9217342be85e70d8a1c443f486e90d76030a2dac4a50d99136671e8da901e601fc34b8d05039218bc0dc80df12c6257c2e486230b9e42fa13dc00d199636a475881db00fe1a5c91086a501862f045b486e3032e202438682030bae174c75384531d55026671e8da907a20034665806907c21a6416e8e1f0b6a0e6c04280f904f61892047c00307c2007c0478621073a136404c800d0322329a35bc33b04ef1a8458f4099811241540ed807f001a1a5c1e880f30132383c657919704ee17242e6857d0bce1b1438887e90dd2030c031914f2282354a13bc69904ed026607983d10112076c03f869700ca1adc25980c30dc6202438680990d9a17242e686c503f51b36032808901be12fc142828b053e44c486182591bad02660ed807f01e6019425980c30dce1fec3c183d1001a1a5c36685cd0a6a026464f9141228a331a366c089001a037c25f82850516447a35bc06501e60f4404481db00fe003434b8cdb0d6e17242e685350afa179c362870f0e221fec3f486ef0dd2030c257888b0216214a362c5cf01f2012c10181b509d602aa35bc0650112037c39f828505160a7c85e82591bc513662cf905503b601fc34b81c90c5e037c2e485cd0b9e14d426c8d991b662c6c673806501d2030c04c86e71a961fec8a08783228a369a26cc1db00fe0f4407986b719da06e440e84d88d6f076c03f806509b206e468584b30132030c67086e722e61fec1f686030f0610b226cc69709b10e7600183e1003e0e740c8800d0d2e336c65385c719ae0f4434fc6a517810e761f081c90c5e035c065839d07a21adc34f8065114a1a94705439d83920e746d98db1255e1b0688788348d6f0f4434f84b3090234240dc86a112c51a7e34b8ec11a1616140dc895a873b003466d8ca7073a335a310c3e120aa37ac6ce83b91c9a01942408e490c4201940ed807f0d2e33d407380c30dce1fec3c1862f01be173429a80991ab245048a3462f81121a6487c8284890341540ed807f0d2e16143528bc1040207f42d880c323261f1a047c00307c2007c34c82dd0d3e11f435a8069011e021407c827b81c209de25f8644811f000c00f83e10d3e1a6415681c90d6e18bc23e800307c2415434b808f097e17242e78480811f000c00f83e10d3e072435b847d0d2e19ac32f808f041601941cd905503b601fc264827710161b94177827b1d3509de1cd807f0e564a1413b828f1a151ade82a8de71b3633c403283d10372161c35589628d6b003466d8cb3194e18341cd90b68d3f384c9428e4c803f007c16a80890512084c142828b000641540ed807f0d3e37fc71e8dd31b52019412c83d101e607c4861469f8006007c16a91cb0d32022416a82850512084c158802300360a2c82a81db00fe00340f8869f099a038407c86b5196d1a7e1f0905503b601fc34f90dd0d6b00346578ca72312468c03283d121851a7e0068697196e367472480f90b0a038426085e31c82175c5dc8b830756317a00fc883003d18be6cc8a5119d9007e001801f1c3e0e6c0068ccb1c7a1a5c1f08da907a2189426685c90b9a15f4313c4550bcd189634b8b5d16d23ab42d585a516b643945af45b59c3e38f434c92e4803f007c26080030d2e0f842da8de71bd636641cd83d116ca2d74231858516b2382c27585c88b6b000c1f0801f0982415434b847d0b92173c24085b5073618940c8800d0d2e329c1e88b6516ba118c2758b588c4b000c00f847d20aa0f8426086970b92173c2408621801a064465b460b855602b22dac00d0322) (q (ReplayFast.packedGroup 6 0xb341ed83c703de003434b85c701a507f60068ca710ae1a5c0e48c97037226020d7c01f00060b341ed83c703de032406a80cf1b5e470c04181af036748dc2d690d10e260a2c00d8079001a328c65385c71956325c08580410372039c04981a10db2202437c41af80060b341ed83c70192011417f80d51062065634c8155862e0aba022c00d02a9007e00182cd07b60f1c0f780dd1b5e1a5c6a390f5008a007c069d25f177901160018daf059a0f6c1e381ef1a8e43d46a586970b5a072467081b912b61ab44c2401f8c621fc2001c003003e0114069866b0cbe33e41ae83dd010e003465f8cb7193e32ec1e78335035e272443c825f195d0116001800d032a007c022923907c2000c06981af99f2003465b8c9f194e0f448e8800d196632dc34c91eb022a325c156909b051e07a453586a319ad0116001800d008a06560698cbe808b000c67c866b0cbe0d8c00f83e1008a034e069819f00d201e486e80c90329034e08a88ff2135011667c800d195e32dc64f8ca706760f444e491a302ce326c193838e803f007c0368003001a01140698cbe808b007c91c806d000633e40c6866b0cbe1a6402283df06ba06bc0a7888f23a60abc0d9801b21b9011600f806d00060634022814f23a6006c016909b019201e40d9c01f247200346658155996618e43068cda808b007c0368003008a034e07f80d2813302647134045803e0b2c91c806d000633e40068ccb194e327c659808303aa018c15f863919b612cc30681550366335c352804517b218b43f587c90dd607f4061404589660afc0068cf9193e018c65381d501060114061816701ce326c8f58c968367021c0f4845c82ab003491c8cb30c1a12cc15f8cf9193e018c65381d501060b2c0368ccf017a030c372880b0e561e3402281af051609e4008820908d632ac2438aaf192d011637487e90ede1b9440586b9057e003467c8c9f00c6329c0ea80830666021c34b83cd071a0eec3528cd703d24b740d99213198e041c08a8cab07da326c10480450025007e001801f001a055465f419f809a021c34b91c6832b0734874401f800633e4335865f06c6007c0aac0ff00d2034e043869700f220c400c804d166501ee03180651aa5007e0c6814f19f2021c0068697195e332c6538c9f00ca0b0c04181d5067618e466d84b30c1a32cc8f892370b5a0b24144828b1956325c01680e7008201ec84d846303d22cfc3528cd68007000c91c801f0212034c91c8d851af207546bf82bf1b0203cc1e882d9001a328c8e78d81011e362403382d9247235fc8858d7b051a44b2069c01f000648e431c81088183084405fc2d9224d02ee018841e803f02ec00f800d08aa32fa00fc0bb1ce6000c91c8e19003e02fc1e2860d1b46003465f806d0166119a05fc6371b460f8434b8e77249613342f18e7d0b0a175c62f86ad177102ee00f83e1000648e405d8e3d1b52387c1e8839b16d22d9431290e11d62187c5b140bb8006007c1f080bb017e05540ca839b01a601b4060419d842208e20cac3e1247217f4715843f2472384c6cd83d1032a389c25f80f30966076c88586970cbe19a470e806701861b8c404870d033a021436285c50b9207b4229855c833b12cc88581db1c26366c079806701861b9c3fd878307da0f440ca8e270d2e072467885870372173c4af89630b8a187c29a842c832b1a5c2c2869e82ab007c97e80bf8c6e02fa069c6970d320134025916300a220d4250894d12a2118c4a540c1820201e205fc00305b2007c1f080bb247201b434c924b01a6033426682410096094422782110936182a05dd239001a32dc0cf90e10d69007e321801f1ce6000c91c8e190c720f14306800d197e368c34c8e7708ae113c73d85e7093639b42ed848517e5007e321801f017606540068ccb000618e475892391c3e076c94e82cb22163a9c06084ad018602fc0aa419580c6019c6b3827b1d2d055607f82cb0dca1ba440587e90e561dbc915819524cd02fe036819c817718e400180bf02aa02ec321928521a636ca05dc0ff247201b405d8d9a82ab190c00192392216007c31c80bf03b64a740aa839b0496110c85380c300ce22343068ea4849703fc165806d0dca1ba440587e90e561dbc0ca82ff051648ac0cec20504a106561cd80ff03b60b2c03682f92585055691c929d1c5638842598155088638720aac69700ce0fb406186e30dce20243fd879b0f06391205fd239001a336c9428cb2816b02d46d580eb19cd02d607a80e71a0d007e0019239221601b4006869708be007c65f8e731c32368c73e80ff0962161405a83c5253a183446881551ce242843c6880b0dca030c073883119f502d673e84b1001a32fc07f8da3247201b431d808f1cee02fc738824b00ce0fb406186e510161e3423484851cda014403c401f800648e400f8ead1c3e0e6c0ca8eb10d4a000c91c8e1f1b5200346658699016a0c5c68281c9055e374c0dc8291126106560068ccb01fe3ab46d4806d0c76178c75385d700f201340259163106a253a00fc0030c720f4c22f923922160c5c321801e816b03fc394401f832a02d46d880f5094e007a0caceb7033a388200fc5e324fa007c05a8ec11c4e0e6c3068209111a460413e40b58bc61a5c2c2819d1c5606546cd408f8996492a00fc6971b76377c6cb839b0b0a02d2001c01f1b16000c6c290551b02) (ReplayFast.packedGroup 6 0x1d4e03581eb01c11cfe31f869c8e7b07b40ae473ba1b21ce600c90588e6b005c82c472f895a43ca320c6410d391cb607d805505421cae38980ac8e5318641574723859a07bc22e472183de1c4238fc1410292045c194471b8af6141c3ae47198bb6135238bc3e908491c4e30b869c833307ac03581988e230b6c82d470f860a0e7a386c48b01291c2e31e869c8e13032c06483c68dfb182c96586cf0f121bf2382c21504711bf603b800708491bee2fe847e847b00b411e46f98e1a080a1f8c3f100f11bde19991228deb03241e546f3a32a01da375c6cb08fd126607e849701590fde37586d487eb0fdc1fa8672854f0154153849901591bc60ee860a8ddf013482c46ed809e4162375c74505d11ba6347835a8dcf0a9c34e4361805e057a1acc3590cca0d82372d151084d1b8e03f90ee8dbf019486a46db80ca2eea139c2b704e51b4e03391148d9b020491546c781e21352362c4ab24a11b0615c92648d7b020c95846bb8106428235cc4b91d051ade03391ae8d6b016483245c7801a171a34fc059220501de0308076848f0194123409780fa025a0d0c07f0341069603f81a48853019c214442780ce109a049c07d012511ae041846a884b019c212442d80ce10b2215c0670855068e03f81a2849b0194126424980ca0922234c08308d1025603e809484fb020413e446f810611ba329c06b221d18ee40087f28c5f20043da462d90021d62312c8010fa1188e40687348c43203438240138ff6004a305c80923391806404878a8bfb1dd43b445b58eea1d4a2d6c7750e7516a63ba870a8b471dd437b459d8f961eda2cdc7cb0f5916663e587988b2f1f2c38445958fda1f922c3c7ed0fa511e64078478841f203c1074539901e1f7a299c80f0fb114c63b987a28a5f1dcc3be452d8fd21f1a26cc7e90e2111de40584768903202c3bc447f8ff2194a23ec7f70ca511ee3fa865288f31fbc329420f8e2e083a009c6bd002511de35c801288db0194300446780da474a232c08b08f102c604280b0815b0214056432d8cee0cb2197c677065d093e036824e88bf022c23d443f811611fa12ac06d04a90a26044828885070224141428581120a12140c08905010a1e0448286886319d429744238d2e165a1ecc6970b310f5e34b859a87ab1a5c2ca415d80d605720b1c06b02c5059603581648157021405540a9810a02a2057c085015d0586035816082bf01ac0af43d38cea14ca1e2c6750a590eee33a8530865719dc19543318cee0cc2194c677065106b604381ac8357021c0d541b1810e06c21dcc6970b39007e22d801e816f076c05b439d801a209a1c7c00d19ad0ce60068cd2866f00346674335801a332a177c00d198d0b9e0068cc284f7003465d4279801a32da13bc00d196509d60068cae84af00346554251801a329a125c00d193d09060068c9a847f003464b41fd801a328a0d9c00d197d066616d91e0832b01ac42a41118e9e04263f6873881a7098493240c3857203cc1e882e6816b012c03590dc8167186c24d40998b5616a493a83bc80f301bc21840458f921dc200fc0030cd6197c00f8cf9047d007e001801f07864a6c00f804500f2000c56282cd079607ac34b8b3b013207bc50c863904ea319412285391a9e114c7014099801a327c65d8337195d01e6022885700060b3400f83cb03d607bc56290f50b0a36c40b88e64808b000c00f804500f2012c85890dc80f30b7c03c8d3f021101e600f8003039201e416683cb008a0f0c34b809905f2108c4a68271125502660ca8d9a80f3000c16683cb03de07ac562869908c643d42c28db11c16399404c8d09066e18ec0dc849f127d007e001801f109e044407f80790112066438940798222000c00f884f016601e40e480ff221e20d44cd86a9133102ce001884f016501e6001865f0cd6007c1af81eb109e0b3434b8699039201e48a0863904ea04243068de71b3633c470e81b90c0620944bf845d08c6127c4b440798006072408880ff003e213c34c80791af236440848ce50c76127c6c685e30bae121c360896680f3000c0e4811101fe0b3432f866b003e0d7c0f583c7109e1a5c03c80b5018636c205ac1c901fe1a5c05a80c38b0a1b0441040b59c4e034c68440798006246c08880ff0cbe19ac00f835f03d6213c166808301c2129403c8d991b62366c6738065057a161430690cb0c76132c05a8dab1b4e030c24383ed0dda11a40aac7730f2501e600181110cbe19ac00f835f03d6213c03c8003003e213c08880ff03921a5c34c8195221e20d44a6827102aa24aa0cac6970d3233c40dc84551c42127c243896480f30b3407f80e1094a020c2c284631c16389c6848065057a039c8b5803500f1044600182cd0cbe19ac00f835f03d60f1c94d800d195e01946518003194e0744166865f0cd6007c1af81eb109e0ccc0418cb3057a01140ca808501f618e40708275094a044422e92dd017a331c0619121235d04460018275001a32bc16686970b8e06cc2d18111198d06ce0068cd7194e1a5c66785e306710656001800d194e328c16686990392325c0fe81b90b8e20a422e8ccf093e121c4b540d383720be440d8814803f000c166808307b636bc1e391c3019e035406481ef003e06cc00182cd07b60f1c06480d501a620c40ca41af89da126a0cac003059a0f6c1e380c9032a0bfa069c1af0006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c6658c818502de05e47bc4b1996323e240ba8f72963305a40bf8fb2962b3b840b38ed4961f05bc0bc8f7a961b04b490687510b362122584c98124192c1e130825d20112c1682c801b049d1b4e369824895a707942a6815e958b0b141244a8d89aa1bce379879e9517033406586309503164484c4a678b0a069252dc4010ce5093615e824c94af07140a44a53870a0dec4e1488b8afa177c44584e4946707240e681152131285e2ca87be938f14e43a448078b6a201c34a4935926a04a40968970926b24d40958ad292ff01ac0af802701c11c1e048870692d3141c4b2c68f0ce5256e2f685f4929b192432589c6928707240e38053015924fe2cc87d492631a3c2ab492b861e04d419749238bda1f3429c861091cb186c05382ac8e0f070c383852491a7015c05848cb8bda17dc406c80d0fad22b60958848915719d4389487b845217ea43bc1270a4521d6045808707b106de1f68d2681a306dc06880cf07960f7a432c4eb0bcd216e203847d88fa20ae2cd8520836f20ac0db88390d52217a3acc6170eb121162bf83c4907b17dc41dc5870e9d20e6042808905f2256a414c30320f5208e181831a836f20ac0db86a9113520662bc87f6902f15d434a4735818a1cd2409c3cb07c11d66045808509de127a34fc229129106de3ac882b11fa1d9c409869f128606dc13880d1019e0f2c43d8922836f02244a681b7037206ec7c241b7929a02140448f29036e3d5a409c08b002e022401480870d3a196c33b893f076e0f5c409881910ca234c411883c9027005c01483b70cee022440b88131052208e11382711b7120660428087032e338c68881bd1aed1d9e06880cf01160f2c001469f9466218c06286ef00520a2c34f80d1049e02140438767103220e443b81970c2e21d404888231e951d9e5198863018a1bbc014828b0d3e185c3b3863f011602240438931102620f441d8845032e216a3b3c02905161a7c06286ef1466218c30b8127011602243b383db1156232c50b88e48ecf185c1f083a7010a021c3b3827110522114456892b012225a4411cf4d04ba3b123b3c307073e1d9c2cb8823119602240438197038225fc4b44931811208a44b4892b04e2401c78082611ffd24ae4958828900b166c402869491af118c30848c588c6162244bc5732111218e045808712c9207e40f812b0252218a40fc817025a207a43fc68d0681212627f85690a4520ae44b8759109223f4415819711ae21fc045808712620f641eb88c50b3e13f428488bb14a31a340a985690256150c83e85229467009c00b8140942f09c4231902f1f8e0cec80949f78bda09c44ecc4630c29271e2918985863626062da87ae92ff0a4c7ef4969810a02240438f4b1fae0a3c7ec49658a120f5a47ec085010e072242dc27108c63f82424c0170052216c145823911fa216c42480c5010a005c044808720b225947a58fdb1f563f5c773828f07b605bc7e94965845223aa47ec96510fd216e43f830710b623f44b2c3b31219257e282904491fb031404280170112021c1d087630c4a257c154822311d6252447e495f87b63ebc82c8fd502de3baa3acc0cf0eb1256e30c82ac92ab16543b249518b0e17d24a7c229108525360428089010e3d3c7e881bd1efd21ee43d83b3120925262f685f69257065c4694923810a021c49589231f1606ec7ac49438d5220ba495c92b1fa9250633b869c927f009c00b86770cea051a498c08b010e143c1eb492b9f0206f47a84923836e06e479746c98d92109210cc219224d246e1659128922f015c0564221843e0884339446f895e0fb4216915708dd2456301842a91f3208455a48f3810612c430548db8586078c8ac48d981de03c480548cd80a62332468c5d10b65233607d829d015923062178032911701ac44548a58af21f6628387d8913b17b42fc488f890e1214798488d9e7205dc78f488b80de1562444c58508d1221e02c8144910b118c7a9487981120b4c070487382424262438c05d006521be17b861b01420ab242ac1e502360592429c0fb0159214605381cc909f0b341e5472387ca1c8c2f348438bd617da41bc4ff0aca148a418c5330f99209e3e785f6904b17ac8b848218a1e108a0a4c1150355050e0a4801902851f963f288f2903b14241e2481b8c4a1f8a40ac6970d39203e07e80ac901b16d418c480b8a1210c2404c7a70f9e17d43268520900314241dd47fb8d1e15823fcc68f06b91fde28384308feb422c90647f382760cba3f8c5ad052d1fbe17c86448fdb0c141d247eb84260a0a3f4c08301021f7a3f2c6a911f11f7e2f686148fb304ec21847d385a647ca3c3c0650f0e4554419915900120922307c60f0c0d0ef61cd83bc8fa324648c78ab48f9745f43c047c9884e0ed61da80768f6f1edc78982c71e290ede33b823a808b0ae41e89217008a0eda3e3c0e90912010c04b47b785760ae478d47b5809602aa2e0c5c10f5b143c1ea47a383ca046c0d547998c3612823c9c05d047208dc018813b083d1e3e0f2815c8f1b143c2db83d48f1703ac021848b012d1e0e0d590e702460f523bfc03b00ed1df62c185cc8ef317c433946358c6a1a723bac6750d391dce04281ca87fb186434e43fb87fa0fec339477181020afc87546fb8df60e7a3b7c63b0f7a162217fc2cd05fd1db618583288ed3132403c475d8956182a3acc02702b9) (q (ReplayFast.packedGroup 6 0x13142e54b5187060dec6cb4ae58cf61a0433e8b5095bb2b7457785a115c92b762d385a515b93a2e564838713891dce04387729ad735ac2b04d979b2e2c726bec01b015912866be84a09a9713f43288d4b07753a1e11383189d071ef4317906c9cff0fcc21f4e7d8c5e1ef273dc053015135ce2d28d729b7f08b46df4e7798ba1aac6374e73805e007409f4e7180a603ec0544e6d8b5616946224e698b5630fa732c6ab18f139663a68625063a39642fc4e5d89ea33c272cc403024e0eea72bc83d063d3946284805d00b20eea726c50514e51fbe30c87ee9c93187416f8644905720ac3ea4e458a02390627f8c3a934308b411589a09c7b1abc3588567176938e635786b1178538ce3578c749c5f04b42914e2b86ce0c626c6cad31b19389e3568bcc88c312ec2304e25880e20226f3c4071b33379c3d58520968f2d1c3548d989c43007482c4e1f9f223e743018f989c3b04ac2914e1b92de1aa44b645278a4e1f5270cc40712b5384e11589b29c1f29c43548a6e9c17101c2fa4e07959a1aa45654dff9bfe2522701c303063137fe41d831e9bf7143c4984d8f9316363a6fbc5ed10790de61bc8a38930b26146764df389de177a6f5c48d127e17e26f3c58712b5378e02a80b09bbf0c0c1b5831894b70ffc52d4dd7954e1aac54b4dc789ea178a6dfc22b135536de2b38571187d36ce048848c95a71abc5694db18d5230ba6d5c65b0845262e357898a9b532fd43558c049b4f322c3558c729b4701540554da190760c726c9cd9312c71ac44b14d9d81fa02aa293c59b0a4d2dbe5b78d9b8d561abc6184d998d5631f26cbc36713e52f163578bc49b27267435689609b232ea43568c049b1f267435589889b1b2c0c3558af29a3f12ec68f4d8b8456210a6c4c4bb08bd361e63985651891361620385509b070fe4261845e9b030b6c3224d7f8c4a22726becab50976128a6bbc1f712b935d60178ab49ae7169c61a4d6f8fc618944ad4d07883204fc1dd4bc197821ab43548bbe97832f043588c6e8f831f041d24bb397661ab46834bb397661ac46184d6b81ba05726b3d1870d5a47b26afcd5f1ac71abc35886a91791357e6af86ad0d6632026afcbdb0d562f1a6accd591abb1ac44b44d5996061ab45634d55805a00bc14480df1569354e017801d0289353e00e823a9a97049c18d4d47872e37026a2d08b0e1d350e2928d3f8b361f5269dc4c705aa0a240188ab49a6f1ffc3a587a70636194429145198a3219ca69ac5130ce531062d58c409a5f04ac49d49638d52258a3fdc51302b21fea691c4e31a3f131c3224d1785ee0ac2689c4ed16bd344635686b1174530763f6908b23f12b0660e8af50d5a2b02687c05d0945342e27785e2960347d45804d0997221aa45c74bc58d622f12683c6a9176134163548bce983b1acc3558ac8970f25e4354897696df30743548c1e93171aa44c54b0795e62b4e3548af4951b194418d4a678cf61a045594a538ae215945714a51958e25a63548ac8922b03c4546477183b61dc246dc06511b5234625588d0877b0afc1de427381de09ca388c0850e21025e0208096917f098c58347e583ba299a3c7c38914a51cee33a89688e1b12dc48a40eb81d61c3237bc4ff14a11b3615f86cc8d8b03d436246c181e61b0235ec4b30d791aee25786ba8d73078c35c46b785821ada333c4a716dd042e0f4866681cf07a464d403f807e039a06cc11b15a5035e08d878e81ab03fc39d406d80fe1a5c0418d8b20ce36240408d7f247235f496b87e51b25009634b81b1005e439c06e8ab503ce000a011c02301ae0a2401080d52136442c0358069049607f4085806f05de009434b80d9156a0cd42578b8700da09d415b88bf071e173429a81d90006462437b83ca824707a4091428185a20a02369c6030da5340603f80810fd933ee26682d501c11f9630187e499eb08b414b4cf18afe177a3f8c7e9045a1fc43f34ced825a2122673c57b07893396165825499c708a4670c26d10861f3c3934cdb805a006411d4cd78422094a669c60b00161092667c0ef0da51f2607e80ae8da71f243694ccb83de1722126c20b0499051e02c8146998f101c44e4cc38d1219fc3428c90997f30a42038bfc8247048c540471180d203e438847b581f21ed265dc04d20ad32de1098238996714242114baf83d205225b7c3eb090a11a2333c4c516dd100608d90d886a7022c035835706a608743398401006519863308baf0ace2f1a330c5650ad62ec232cc6610cb2199c336821d0596449a657c057015132ae2b4856d0ade3072562c6031589329e0bc8fb69947196c32a8560993f14042904c9b8b2606b264bd17d0125039e0de80e7012922fe2cf80d901aa01bc0358069004a0084334865f0d2e092c5b6909b0ac215042e388be98b7413c1dd40978526025a61cc16f1e452fce1038246977b1ebc2da831e9777082c36f4bb9845a2e9618f8b99907617ea5c3c069170e09e25c9d1db04ed2e2e01080150cee19d40a24b8781b201b4034802516da238600f833491bb237435488e0970b1a5423c87fc970719b4330855c96df164c2e44b6b8d5624225b2c74b063d2d7e30d80a709452d761f6846896b7185c22f4b4d848a3f123e4c011000a1f225a0c5eb0be92cee17c83e496731b3c878842496671f2c04a480d901a210a590ced302e23b2258dc1671dbd) (ReplayFast.packedGroup 6 0x58a590c17b16413b767bb8edd1da12c8658c8b209edf12b425b8f6e8893112422685e6a2cb14bc370505183da41428b0c0cb20b143fe08d90fea2bf01340a2515d89860fe403c515b846e06748abc30b071a016419551518f0e109c36fc00b00221b7a8a7c3f31d2d453630c82aaa297044c0b0514985b209528a3c1eb02c54516097882287ef03bc1fb8076a287129c26b51418276424289fc13b1015417e53e8573152d29de2bb857514ed29ce539905ea277410c1e245af8b5e133a89cc3c107c5144e289855ca26f0e348485135871a1db23e8c5ed0b0e16543e885f6a2671a5c4a04e9592523a52667c2b7199d44c603092789b574b5c69d8dab0c691d1e07b82e909ae14c43a3512f895214ec38b512d895e0fb421240e78236039a895c3e90a3e102a7bbc17902de3dda891c0ef00ed3f360ba8fcc840f12dc103911896d72dac46e460990621822890c44b0775447e3e787e110861f467a6822304de0aaa230c9190c2e11843e843bd83b60ef23ccc0a70f311c460f78710812f03a404b404583aa011288cc6030dca2b1288bc2f705e2038288ac67f0d294446187832a9b030b346c04d17813a345a69ad0a11a69443e07c80ac9dbb05e40b38edc91471ab4451510b83de0f1a2e0c3d507ae17040f480e0a21314242869098a20f07340e48115110d42f602d8144a13b39b484e8c5ca0cb42f45ed4ef39232000a288c68f0a21330e66190649da70abc15882f3051127261c5837713912c6e23885de852b09c414a48218b6e20824e3cb191de62c6c76946bf84e242e44e38612847f09e435f823ea20b16dc2f051038d2e42844b24b9384f2000c5c98256a20312fc2e549658a1e259287fc1e502bd437e06d90dea1fb1c2417f46bfa1a21afc147827681d7010c07550f984260a1a7c7c6a91f1d43de1b9837f156143d6357838b144943be0f39098983b09c460e50eb804607240e68087219e04548ea805b00060fcc0194f8f87060e2c4e249cf8716273a653cca71f1e3b5c0b78f7ca1d30be41584ca79df6329c7714efb82ce05a477d50e187262cea86ec9c50d52270a788c0fb1e21435617c82ab07c2434e1698288972743445c950cf806200b434b909915120374865cb6d0005431e1af835b03d6057a7edc0c91fb54316277880ea17f0b5c8934d979b2e0f5a859d0b3154d42f65d183a916ad42ee1858964a1173a5c1eb4e4189e2390460b4f05834e108a5eccd1f12312c768458b1c958f2da41388bd8917f2b1c78288bf200542e611391f8a16f0d7c85ac11f0ce52bfe55b827115fd42ce6498271174534d63478d34a16304c401950a9872a0ca2853c30d061e00ca850c31121413c4654586448933015c24c478f8a9e151c339437986f21aa43c74ac79e222b1a850c3130065192684b80028a4319242904b1d96ce0ecc58e509d8b4e30ea846c331065e0c2c1ca506397ee118c62f4f1184ce09647874e8b82760cc25d6cbad20c52b268218033026610c21bec67106b50de6564837d06f22c0a564cbdb07062b221bec37d1d152b1e80a88bf1e211e3e563878f06fe27ca1b7d08d06de0e144e9508d963a0dcc4f9508b875a0eac5884117822e04643394fe18cf63f8283eca2320f7091463c506d813a0722835c0e1013a28ca832c67d189d3e767ce8aa987062aa2831d06317612eb62ba856f1759418e2b48bb688e3127c3e88471125129ce2ba856f14e5417e53e8569150d2e665cc8318a0b70ddc55950558afe179a39ec55d0e7a155a30ac26f08b618521e4c0cb01920f22829caa1045a2bea826c22d045626c2308c5ed0c21402e2d5900aa08b15f42ef50138ffe1a52805c50520d540262be886490ef141443b500794d21ab45534f7b9ef6327a7ffc57d119d3de61148f889cfb08a451c48778d1a3de22a1c4ff0d1a054c73e8543031a1ecc0e387a710ed3f86342868716693f7e6e7879c9ef317b47bc4fdb819a17327ecc4ff1bcd39362808e4c89e314042828c0e89c313c427080e09faf15bc61f4a17942e41127eac5ef0c253f4e109908c9fa315ac6044f7f9efe0c626d0c22d1b4222727e3d07707c93ede1c983dc835f185c20c81ae976b15d45b746618cc22ed27d9c567188d273e1bb89ce9f5f105c1dd47158a621c521bcc37917b53e765a88ac78f1e2b1a7ccc57b0fed3e2e30b84a29f13101c2938cc68db342a426a46018c021b626b7cd6f1e9939f63468e7c9d3f3a7c3a44e7d82a639f2709c22d1c253e1627f85ed08f93e0669f8cc69eff20ec44e4e7d9cfa162a6ccc4ff080e15a46cc4f7b9a7e2272415c40709fe20ac6634f79845a0c0c23c8f598f9a25227abc63f07c93d4e0c681c6847b016411e4e139c26291a7a8c08d03913d362f686129e970a5c2d687d69e37352c94c4f15845a232a303c2450c0d3c4e0a9868d0a0a16849148e7d9cfa150a780c4c714b62ad226fc4df25a93bae50b86109dcf149469f895a9dc308b47014a9f8bd62a7a741c5050b423a0c91443fb87f601e276acd3f0bf53b1662f86a91ced3b062ad855d0992172275fc1c71d73072475bc05302893ac627f847c9d5739f48204ea7898a2462288c5110ce53a9625d89189d47116c201849a9d3f420c2c54e2b8606089c7154e9b8a0a16848364985825a261274bc4c508bd2aa61bb89b5070e2aa274ad0670aad3a462bb8c1e9b2f))) (q (ReplayFast.packedGroup 6 0x44b489785351e3e47fe0f6815ea3ef113c44780f5094e175c26a879f22aa44b429b91f588ae3ce28f9d155225a14d48f981d303a23c7c87f8f20a3e708640338083094e03d4305879b08ae03d42538f390e32113c447421985660ad415b8f2904323c9a0cdc19b224d47961f48f30a3bf03c403b51db87da0fac79984391e612eee0408bbaa38b098476185d58baa419622a8f368bab180c25b80f71ede3b0c22b8f391e4647ac3cf9155084e10ac1f685d50a6e3cd40738f3a9edf03dc16282610da5039e0e981d11e3e3c840e680e69daf337c66e869c8dcb3c8435bc1d11e45175600582bb01ee12a403392cb21e614c426d848307da3cd41f38e970baa3cea06ac44f1e62110c22a8f331ede180c1f486e5089e3cc404082c500ca180c35b84b707d23c8c1b98f2d01aa3cbc22a8427238a3cda3fac7f52415030e06183d103aa3b5a04ec09d0399417e27a85e49f730ca48488b0b80b205020bacb0b194a05d46a44b0b830a05c464e43ad8aea15dc60d43a996962f3c1d48b9687570eac58b83b316c10eae1d683ab16152c7658e90649f3b2a9c54c857114fd3dce0bb8181030e3dca6a3cdd70d5233de3578a98947b32d41e88cbc92e729dc82f492782b62486347855a8de71bcc493812d12411bce094812b14791626282858885e703c43799142837b19dc17c8397037a476c6cf41bd837a0be46a382fb05e6477c00d9126889b132c05f803100f106f66a382f923a63e744b982fb05f2186432981bd0899259e65f8c82889b19dc1cb837923ba060c72f41bd8cee495c7dc837908a6064422691dd23ca398c2f18cf71cb6073425181bd0916175c4b351eb8952176c26d4f9d8cee0be41cb8d4712e6195432e86750cee0be41af8f9d23c2356c0b3915f1a51351e33b82f9072e351c4b986750cee0be48ed8d9f1d6e05e48ee51db8cee0be41bc51d1880e13fc7734d47a3e603c430c8d47007619dc17c828b072e0de48f591d101261b748ca807704ba476c6f651d1836a47428f9c67705f20e5c1bc86431cb547be3578a1ea3db017420f51e58cee47928f5c677072e0de467b51e5872e0de472951af8cee0e5c1bc8dc0a357015c33a83f3235d351e17c8d472355450e24291429a8f25cc17c867723ca06146a351e58cea19dc0bc888723b946ae33b839706f2367a05dc675003602ea4b9c67705f20e5c33b82f906f246ac4b981131ab605bc6cf4973a3560be433b8972a3c719dc1c88f9d1cbd477633b839706f234a28d5c01905f60be48ef4af18cea19dc57891ab0aca15ac56c51ab95e219dc8ee91aa95e32bc48d5856718e608ac5114af18cea15942b58af0a3c319dc1c88f9d1971477e82c91d2a3bb159c57951dba472246c15751d38cee0e5c1bc8cb8a3a319d433b814312e70e5c1bc8d9f02f234a249bc973025a24da8e7c12d025624f2090c12103552c864db89a113dd2c660cb908482d72c644e38b211d9605ac76c48d78bde235a3b9c13b0ee53d9627f85670a4538762808e1c912309c404580850112021c0488f651e9e118c0cb8890a39b15fc467483f8d5e20fa394c08501121ca28e5c017005208ea775c57f086116262318eeb0b1147260428017011200a411d82a8836f12bc0db4193a17204460888294831f063c0c98d26a38f455421351c58f1245ba8b3c3d722ce0f528e1c4730b720f528e0c61b05e2445c2708473093d46fe15780fb015546f63548c4a82ff19dc926417b830605fc0bd8dad08ae32928ddc31707c946de8db8ad8a37315f42db85dea36f101c5654e3d81e203bc71f4dbf9baa190c6de4af1984608ac5044a938d52282a521c9c115e208a4521493f9b7e2a4c1138a1e891f123c49f85fa9a5f38f462247dd8c9e0c62313c6cb0fb9060e2b18677030605b40be81811a5e15d42bb8d9f1a9232941cb839306920f8418b8d950c4e46ae33a86771836280c1158ad09a5f06040be8127236e34bc8d551b7839a064465251b5a1ae17d2697c6770aea04b469751b181420ac28d7c495083d46b621b8e52911716f444551ab8cea19dc56c812912ed46a64bb812d1275207e09386750cee207a8d2c6ad18a946760968afaa2571aac648481f8ee6207a023c0472255466e182919984e20e92303c68b0c0d163e11583670606232a1ffc3ff0b1e2ad28cbc3d7175e0f528c9c3a7073d463e02980b09a6b0c341944bd19a6a00ca5b1c245060e0cfa532ca6517a209c45b1518ba11a0e5a7dcc677072d07660ec81d103ba3ee28c0c0ef2301461e34c82ab1725460607980f71df1443e33a88148097012c887517f80aa203a8bdd0cb07e6000a8bcc8190af245de02d83c4a2eb0ecc183839e918b14144624119822a04642114ce78a0e339a8b9c4ef093545c6626856918510df6331837c849f0b5c12746d3896e1b4a8b7c1d501ea4b2a88cc2d505113df61f4820b096e446278cca2b138608b44d84ee3844e08a457b4edf864e0f9276bc20309b21d0a72ece5d1dae05cc0b88f189daf397476f81891dc539760c3818502de3f2a1a7c255224e0d3c10e4449889214ac2eec4470bcd112622485dd02fa15fc2f385e122de329a2eed05508923b5c72e816f0bba45bc0c38f7c9daf39742ee916f1dae3b260b98ec8a2df20642ee81ed086214340af4a138d52284a8b5c02503f945a618383a0a2cf07a40d54f7783da) (q (ReplayFast.packedGroup 6 0x34e05c811b1e4201fc4ee9131007a2a0203cc079095a12dc0fc407980ca2c1405c802102363c8403f89dd005e485c3a2883300f23cbc3608f2280f3037c1698f2904162b1403c8f328173046c37240798aaa01e2010cf2302aa3ccc08f8f3d004212b4904402182363c840e8807f13ba009c01081cf01a60384071911b1e4e0194965853102aa3ccc05c8f35023a4574092843d1e761b1479b4155823e3cf40aa80270042073c06980e101c6446c793811b1e42277430184b7033102e60e780b91e5e0ee40ac83ca87730ee479980d3005e01e21dcc11f1e7a446c793860302aa009c01081cf01a60384071911b1e4e046c79089dd095e066635b915082ab009c01081cf01a6038405c8f2f22363c9c0cc8f3308863b0c13182611e5a05547954199804e00840e780d301c202e4797911b1e4e047c79e91c51e56480c76182631e5a05561a483db0791047e31880d381723cbc88d8f2700ca046c79089dd004e033425284bd11f2034c08f8f3302aa3cf40cc84cd098e3cdc79d8f3503ba23cc32b41559e52471479580d51d86098c6d78f2c823f034c88d8f27097a23e479484a501723cbc032811b1e4201fc4ee84c90986132c79d8f351e7a07742c292cb02aa1af48ed8ec304c609847968daf1e55034e47c8f2902363c8408f80d31e66132426184cb1e760ee479a8f3d0b0a183450c40d3a2363c9c25e88f91e52129405c8f2f00ca046c790807f13ba073c0698f3d099a3cec0ee921710664c1423640d38416129408d8f2113ba2b14301872517761e240ee80d31e760fb42628f34897b48ac79b84bd244a3b0a25ed22b20c9034e25284268173046c7908107005a02e406986ff099e133426384bd1e75133e31880b8897b3cd43f2839b22dd11762688354834315541aa40d38172068408d8f2103b6446c793806500fe2774267824d1e76034c25484a71e663cd42aa915c81a702e408d8f2103b601fc4ee911b1e4e01940d084cf004e00840e784a501c2093479d87431e6e11740808f231e56034c761424d895612d40fcd2091e6506860108027039e038c91580e109823cda05cc11b1e42076c0838021004e00b40e78f3d049a038c91580e11e6e12f425f84bb1e663cec79a86a50b0a02e43c886bb22dd02e69158f37097e3cec25d8f350b0a02e437f852d034216c40fc8f22849b3cf408d8f2103b6446c793806500fe277425984cf22b214b48aa824d0a6a137c3868f3289bf14d408d8f2103b6008401381cf0aaa153479d8f390d4a1ae446885830b0a3cdc79a84df0abd093608d8f2100fe27740ed911b1e4e019425992cb02aa485c41987691e7609343018f3322ba10f479a84371e6e16143338f30849b446c793802d039e0a24794824d0666058a3b4c4b3005e1da47998f7722363c9c301806502363c8403f89dd03b6485c419802d066609348b7c2891e5112ce08e811b097212dc2598f3b1e663cd4092915c93bb2774159911b805a449a792c1871e71277679382bd1e520acc47cc02d0511134626388f887ff073c0af435383ae48fa10dc26122450596799821b0c063c9c22b891b1e723c940b286c484373ccc1f484a9084e45543cf86c480bf3cc479983e90952019c045922b039e131431c8f3d1e46017c03480ff2406446c4ee82cd1e4e3ca4797860303aa471c8f9405f8116131431c8f3d1e463ccc79884d1039e337c66e8ec308b2086c3018f2712360b2c88d805f19ca449c016921507fe0d4c78f421b87d212a40338427030a05bc3c48f2d1e3e152c10d8f7721fe3c9c1a48f21058a3cbc03f916ea45703d47914a81886e3cc2464c03d1e61073e5408f3718723c7c0f28f2100fe073c4648f2700ca3c8c07a81eb1e5e0b0c0f6923f1e752a0654084551d852a0654092298c6e3cf2912c0ef0c863caa911c99f1e4547d61108288960b03cc79148c9a4463c8c4648ec3160a0d34796818923e923269118f2301b606144648f2ca4474864064801b20b23c8c761899f82de3c7a154cf291e4a3cac154828d133d2c1606480db160930e661c92219e4648760b991f4a433036c8934a81950247ae79c91e5830e3c8a540cf2301b605bc0c28f1f1e5a2a044648f2695032a040b78f1f08823ccc07681cf00c207ac79782c703ca3c8403f915922aa47ac22591e5084d47ae30184411e652a0625c8a811e7607b44464a81896e12b4799865988763cda235c54108550d5e82c8ec286ab132c03c419b81fe0b2c0cd421b8cb212a416580f1043611ac01a803b1e4a084490d834d212208ea10dc06719be33748ca9239224e0954794802d04360d541ab86731e5e47cc0e781e303b63cec5408f2088d7477c165891b04aa47ac79242c1894e0fac235416580920fa407a84a900ce1e7c2989155225e1c5c78f85350a6e3cec91c81ed1e52020410482c100264b2c083816503a6075478f83551e5d42d608e90b4a42b03fc61ccc391d85484e0b7921182ba3c7a907c1d71e45482621e8f36a40f022c79a84551e6e4816221888f1e65480e03480ff01c139b63548e6ca403075415c860aa3ef06ac79051f381020afc8ac51eb84d20974796834d1e4d21c61fa8870911f03d403384a70106223c795821923e61e7c8ac81d703a6074479d8f1f1e42046c8f592571e71223e8fb8f3b089e223c79880ff01ea129c22b90591e72006438c879f22aa) (ReplayFast.packedGroup 6 0x1ae62fb883b0c4d170e2e18f048d6f13d42c046598aea304232bc55d02261cf2319c24502a60d0a313c3050639184e7fb8fc502de3c3a23fc6cb08fd17562f58e0a8b670c1c94c45b18952135a2d3c0430816459404a455f845a1f3c3a587dd0bed152620181271b4114b630f8fd489bf08dc11d8619249113662a590fe89a3152c7bb44cf825204b44ab44cb9ce617c4838801b027d11fe2f5868908fd130e1828b98897b24844988159118112ee0d581b103d20f52259c01b005a0502249c11503911246193888688db24dc095812915a9117625d8464885b12c44444429a3be12a459c43ff8392014c0e343b5876a44b20dbc083036d0f3e2038ee687932d8c31386068773184c4aa839e86af186488741ad822a06b219dc0531b390bce02980aa85d308ac72b42d98d5e2fda168d09d19010b362dd8f048593195432f904685530aa41648ef104ba3fd2164c26704b23bba154cfe91dda09847f2419983321a5213ecae9137e29044a78aea8493209c3934247a14e0cba10cd1572269082e18583290ff208cc0ac803283f308ac50e41cf870228720d2c22b1195066633d867d18d1062630d82b082c732ac0b185750aee301a0b1ccab02c631120c2c4eb0945058e6558573181d057661b85a718b105560f49098824b0be41ee411f860a08b48cd827119ea06ec18e411d84e245d2083c5671b0903560c687ec81a70eec05cc4030bf501e60f785ca80bf08cc09e832e8043050c4e340118926203c00e8d88800b03d43ae4001800230e478f4001800a038c02f8ec300c200840e781890a6a3c8c00090f10416484c0c2818702aa3cb479c8f27069215347978f3303aa0b0c66940098bae16ca000c79b1e46017c7618f25000a000479181031e6e06242a586c51e7500060c480011e66153479c805f23ca3b0a000cf2b00123c9c15b805f1d8609840c4853500021b3c87890e300f207e41248011085101e60c4853500021b3c8788f2b00123c9c15b805f1d8609848718021039e3cdc254842500220494123400180be3b0c79580091e4e062429a80011e76152c8f54001856e017c7618261096a483c00280e300be3b0c03080d503f2000479b400980be3b0c01081cf034a0572000c6fd0002477a002c009000a034c78f4005831200240838f3300be3b0c0028f1f03c201e479d400581723cdc10c81071e66058c793811d00be3b0c2a685551e723cec2e880050f3e047a004c0b91e6e08640838f3300de04740b18f27056e017c7618261160a00840e7827d1e520aa4798803d049a44c436780830012438c79a824709860ccc43c81988553041c21b8f3284fb086408e81631e4e0adc02f8ec3160a0184040915900be3b0c08e81631e4e098405c8f37232a093479881071e6610d4002424d807a477a10cc05f1d86082c44681071e66086479d84ab0cb108660838f330a9219640838f33094e457479a420b820e3ccc01081cf02be15541268f3a83f3180c9144107820e3cdc914805f1d8604740b18f27056e098458286d2820f058c793805f1d8604747b78106834b0554791416380be3b0c01081cf02c5039e15a80e683333cbc19d921082cb00f4179411d9e56337c66e873e81cf0a34174405f9e46017c90e8f1e80bf41940c48f2300be075c79d85551e66223c0738f3480bf062408e8f2b089e06640b28f3b0aaa017a0cccf23240a3cd20b2c11d1e563c8c90381cf03323cf4221811d1e56113c79881651e45066626382cf2405062601083fe823b04740c4844f1e61062622b83e91e4612a410c922b1e72176c0cc81891e5906660338f230042073c0af90d90a6a3cbc21283d10f0a455426c9159040601fc0da91f682c73c8c9098155830a3cb41a6899e800b0adc01081cf232a469c002888d024b0ccc0ae411f960a136a08dc1d711e5041e79e86331dad034e0e98f228043008478f80d324423b0a06ac7870dbe10b2069c021244502e666f8cdd0e150016130821b000a091a03cc549111900864ee8107005e046c790807f004202e403c8f3d059e0b6c16a82d91e563cbc7948f27160a0e6c03280d31e66068479d845d1e6a1f9425890ec81a7008403c8f3d05b23c9c16a8f290416006406582cf1e56034c08d8f2105b63cbc1cd80b9020e00b4154811f034a1c0439880d4823f006401080cb00f23cf416c8f27059e3cac4ee90591d86019458280b902363c8403f8583023e1b4492084af09523cd479b821b0922232208fc02100f23cf416782db02360b547908f2f1e520e6c00c80cb1e560b6479380d30552082c016916d01ab1b34145823881a709841ab407981a61c7401080791e560b2c793806502363c841648f29041602e403f89dd0966490408f8f33158a035403a8ec2823f008403c8f2b05963c9c03280b902363c8403f89dd01a612cc920922b2411034e08d8f21004201e479582cd1e5e0b24794839b05963c9c10580b901be2774083802f22da244413e81a50c1a160c55a8f3480f3046c790802100f23c9c16b8f2f05a23ca41cd80d31d8600b409282df023e3cb41e783e313ad047e016811e824b09ac796811f869a094a069c02101961ce203cc07904c2471408e8ec280f32c1403c8f3b0972034c76185d5023b110c79940d38172019408d8f2100fe27748ac9155242e20cc0e780d31e66180c56286db00220ccc216853502c5)))) (q (q (ReplayFast.packedGroup 6 0x1aa435889f49c670c2c1a4815f02260caa6c4c13d1b1133d61558cf5055938be8bb84308cb315bc32c4e258ade15dc6234e1389ca179a6fdc115036136be138902c9b430e348a04d9d8b6e37ea66fccdf2419362609a803287ab16e41ea91c30bc611d46c44d8182260d7a189c313218d267e1e080e0875713fc09783aa889320642bc899f024e11226bfd1910e1d34fe2bc899e9a4f15e42f04449889206fa407c61722650ffe1f283df1676213c0f781e70bc6342c0e483ff101d348e11488bc8e0f23f438385e099f70c1c2c6c2710b1933d602a823a823f17b408f47b985fa1ee208fc11f0bed1c7622d871c942f065c2828a168f830c0c406458d88c614140cb87c10b19285e50b89f699db065c7894cdf832e3a7a66ec7cd0a723d32669c2710fbd330e1dd885d0a1a142c1198231006514a633a86731e0214a424d4caf860a3c52655ccab195e121c2428f68995f40cc2458f6a99573db481c84892069325e87783e098b308c448044c3845a130a61ccd7f0ec530de259832e961318743034015802a2c221dec01507790e1e00a838686e300541b84769802a1da23a1c0150e851c1e00a8706848f0054123420b802a082a25ec0150979301e00a907897a300548864871802a21c25dec01523812ebe00a913a9717005488b45c1802a17025b6c01522052b2600a8ac896d7005485344e1802a13825a6c01521412cde00a906a95af00547e34879802a21e2390c0150e41274600a907681c3005407044e5802a1392019c0150065240600a90428fb71f6c303437b99da0dec5de48f78c362502478c30721ad22ce4598cc691db0d248a347838f060f62473c5ed0b652376712901287570eac71748c7825a0da44c048c39a7e212237dc2710df522f64598948916f186c05382ae916727443eb43a1874e0e82366c45b1bd5105e05888d300a60eea104c4170789010602082910412024c56b86cc915f005409b90b0913f044c0af4899a16a057a435c3e90815081e1f4820690cf049c89b485d96da0cba425c13b16da1fca416c13b175e1fca1d7c25919590cfe30b894084870c1c12183af067d20165d7832e8a8705bc0b38c9882eb15d4095852680d73e7c768825d1f2501a60958f748047167c2a14015802a0d9444f802300d601a40ba872b8e7e0f92063c2711add01be0488298802b01bc43386a90d5e237459b88c70cfe473445e8015105a2014573401590ce1aa445e806f166e231c01180c7002a212c0e68899161a21ac33b8b170e55212e01188ed117a049c5c583fd0e26217445989011ef2212a037c8670d5e2374354806f00d215f427a845911ee23b4201867d1682161c40186950d5e23743548575239a22f2449c1531699219e5e888670afe2daa433cb6b11e222dc5e880230afa230c4738407115e185c4a08867161a224a478c8b717a2158c4788b6b0afa230c2a887ab0b0e2d044734bd1919e2daa5ddc5690aa12ebe33884308d9f438c367821a970712a421246eb8dd60d0a5b6c67107752cde2b788c6963304ec1e94189814e0622484c13b077619c4195489f9212227a12fc25f1e052c5e30c8940914f13d432246cb880e1b2a44fc8a70d52227a08fc7cd0fae46442d685b5023d2c162828b1895cf04ac7b24a438d5238ca49fc93f14852b7656e8b0515cd27462d682948237175c08d4911896e10aa3b5c211009e2cda1dec68f0aba2e0c3348671077919ee33f867a8a2f1aa4512451582563e22288c57f07a50ef62888bd083b7076c1de839b0ed624440d143878d2e19cc1b8c5170a2a00ca1b6c36d169227441c38b1686db0dc4515836d17990dc61ba837113dd2d8e30d818496bb159c2b88a0c895b12a425684a7207d2ce664b8780966f45848934b2989f61912140c28121a20d6a3e5c4c708bd1e2e46487cb0f152c260448cfa8de301fc378411b894e03d408d92908243079c0904b0595ea16ac56f4aeb9cd231d2574d0930d292b563f289c5158b08a41158a4695032a042b4857516692a06594856f165929060f583df21bd286604082b522b1149e20385271c1527760f484c5213600bc5b649d7893e32bc24d49c788aa128a484c6ad0d622422493c5bf124d0f1e6c083c6937f473c4bc812915b5267e28383c493032c248444965a35204ac0948ad892af15e48824955860a069215fc2c3057e40424a8ca390d56288a1d5c98106390ea61d583a8926f199432e866b0ce247d22f2cbaf0bc919ee340867b166d24863558c5491f34274637446b896a11aa479c57f10c923462578b5c8583121416048c989521c5a460c61b2265223e14f8fd2847f43ec11f488d8c2e45ca444c2f9229920ee30c90e89067141c8bc482783ca43222a1c5690a851fe630c90d48b83143c2e04313862642da3f6c6191da5011607980448fd71a1480547e5862a384a0b6c16d1df51f7633b90ba8f231a5c4b247878cf6330a3c2c6171a451da602c908e8ebb12c424285d70cce3f7c363474383ce21e239cc2d50fd51a960f186a524d11b2e2f585670d951cc630c87748e4f1a2c5b1472584264462365c6cb0aa11c8e08482988e3b06341eb470d860e21fa383c72307bd1c0630d87748dcb1404844858b02a3049c7a9414d82a2053469346df8bd6181a36dc7550f491b4e2038d850d9725443d546c1880e13fc09587068d771a5c2848e510e09) (q (ReplayFast.packedGroup 6 0x368e73f800321f642b46d14f21a34609d256fcadf1d453c6e3548a2c96c32d8404583f315cd11d623a80e09d473cac4e94e8ba146246c1ee4e3992ea0f925b5ca8f149a296454b8a8719da24ba573cb6b15cd380e7dd8fc305223d026efc0cb01920bf44094d7394ca27f2233c467049e0f8263bd0031ec20a448084bcfa43642ac1ee426b805e00740a0426384d609a413190009247248c4a44b6180b601741984b1b989231842d58c8a95cf36241954adf82a62842568c15316912b3e607815316592b1e0a98b42957f09c453e40df81be463255ec3290656016482b471f8e3e0cc255dc5eb0a4d299635489fe94c324a46854a5f8f9e1f844ad8ea30c2128ee2778b1a92b314244ac83f307ad27be20c88008acf159c46e42af908631da044c089010a0aba303c5ef0c3e181a2b5cadf159e15ac56849eda2ba1162123c231048d279e2f691b4936f088c46549598a12422c659410792b2041c4aec5751765147628e895a92b347346b141078d62041c8c249338456380a083c107163d218618c864b0d29208e0fb8a608df303cc37c47ed99ca45243224503860e18ca267c2611ae50db634b8b16820f1ac434084cf06da1a543ff8761020e2d845e74107820e133c1b683950c32250451d845704f5133e35884cf0d020ddc34a87ff0f9e1f844a4895b08061abc28187ed1046223422d87df0d522b1a3f6c68106ee1a543ff87cf12921abc8e6850394c208a44f644cf820e133c340839506ee1a543ff87cf1292088c84683290cd60c343f680530a0623dc05545038c32032c17d89370555133e35881070d020e541bb8695099e1ffc3e787610fc225241118e8b0a06208e411822914be237452e482393ce23744f2450392b6100c2418a64899f1a0430c86950ffe1f3c4a48223215208963358940820f1ac43408aa90d2a1ffc3f087a70e961f3c1ca810712ba1fa44a4895b1046012429a89590286133c4db893310c22af4112812b080a148c7d4850308a2110423b8fa71f4a1e045c149598d021a543ff87cf0e9627bc30c8f211575208e3408aa90d2a1ffc3a5810712b21e9c55f8ae7099f133c4114ae792662b9c55e4abf8d022aa434a87ff0f9e256c20185ed1ab21d2c1818f1a820f1a0455486950ffe1f3c3a589ef020e0e5455486810d2a1ffc3e7874b13de2aec2be8a3ba3c639841fe49ef947627bc5318e2b158528ee4a489a193422c841148a3a820f1a0455486950ffe1f843d3874b0f9e2aec68286190bda25244ad82230806185483281070456208c09689e695771abc5608e3913da08ac6ef4107957e2aec0838abca0cb1dd43348844a02709c430f8f4c9e431dd42bc8e6097570fa42144b599e420502532cb590c2e13b424d845b0c221f7c563861f14c92d665ac8baa9aef1aa45d5495d958620a44ae4959957e20a44ac4bc3a02607d46bb8bc28f73185c3dc40098956002238cc0f50e31410e5218da692131dcc484482986d220a281fc1e721cd40e62778f8a9f5f142c7d75035833e458a819c6991da50536031814c8dfb019c37e418f80fe063a1e4c68b079106de03381b685d30e0417446bb8cea1aea079c0f3240100160eb80048013075c00440c381e6030a605cc0b22e11c662548718a05b09846674615916e18543cc501392ba08044c3471f80b61c7a805d14b222205827faced708be03740a48eee9fbf016c20f4fd79dd621127eac6a90cb12d665ac8a5c9fa71dcc7e8c84b1ef21fca069c223064e034a7d9c5630bce058a79ac3b30e193bae20e84151b1224047754db7878a0f4c2858d888927124c0e642a78afe0a9a61ad089186927062bb8fd68b8703242e14511860e4662153c3930e0d02762bf813b105a10c428881cd0cd23cd44a0809d054d213e0f7884e90a70a8442949bb938215c44dd4adf8ae2159c56f4b318cfe1a045984d73856e0fda620c41909452bae6b98aea982330442b88fb2931b17bc4c64885832e221260dc55b086a15822d2cdb7183505760ae85a518813f1e09d8f989f7315d46124f9f8aea30aa7c9cc2b0ae231ea090c12103ce05241954909827624241958f79883a10545b549b587060ddc4da4ac7958e29aa7bbcb450ae22cba7bac329066204dc5b548af915e2dac195455983de07ac2ac4f6f8196032406683cb180d1a9625c86a496b32d6408e8ba69edb01640194b0b86520cac8d08b0a986f0c3461b4b1f8d621aa458f4f6b8c2e443a7b4c6af18ed3c9679282aa9ea70c1c138907e9e7b049c0c681c09e773b5c4054bcb8b7e349a5b0ca63179604745b04f39831a3d4279bc14300013cd62f3849903990eae18283aa9e671aa4798c6af16893cbe3548f2d8d5e2892795c6a913a9367608991fe822f045c0a04b5d80aa01640e64a8d8b6a2a323c6c78d1b063672500cb5d14013ca62dd85e2924f141c2bc89269e4f3b0c0014c11983e15ac6084f259b460ab2279c4f309c60382791c39706bd3c8683881169a0b1ac46824c0b8aea15bc6054ac9882a2b2278fc38b071227ba789c031003a08e2781c01901593c063548efb8d5e31ea575caeb18ad3bbe65984c51dad170e0d389428a1f143c2e14ed78a12465a62cc993153a02445fd405f80be3162768c6750d2e14243394ec391c208fa74fc4e709f2038260dcfd118352806500856b140539a60c882ae9caf0cac6c08fb89ca3) (ReplayFast.packedGroup 6 0xabc31946cb9622254c5ca8b7f14b22dc44f08153045218ce0488f3e8aef2e8c4ce8c6f20a20abc0cb8faa8a0708a40a98faa855f322c73e8aa6821b19dc34882af0d2e0cbc093918f0a060ca461b816104d60d9412982870be219cc27e856d07622624086898912fa302c5398a810bd627044788a74821b28040868a0c8763284450489e10ad20ec22b6c6a90cf6196434a87ff0f4e148c5bc8c25185e239c59745278d961aa44f38659141628b429389fe8a331ab451c45038d2e19dc7d842af8a320ca41b282af12e215dc31989870ada2482157c2af0cf6140c4d14519865e463c3488677239a30dc0a0826b04a6013428c843f1e4d1fce4a78a7e8d771aec3f94a5582761fcc8d081c7039a015455f43f587ea1baa524c27110b528be014802b0be128a633b8704942f13b422c49c78322113c4e34a0381ba117a4fbc0b1015e006477849db83220c5c15647c98f92179a4e4c389139125c64fb8a110ada288a4b3c91d13fa02444d8495f97f231842318c8690b733744a447799542091452646eb842a1de21d8c9d313fa28ac5088a09146a0c1c2038f84841f1dcc09d8cc3083a10540dbc247006504360868b25165a2d245a98fd9166904364be8307021a32346418967189a257c614410d86e60c1c4be824510b617bc37589710bde09141b9830704e229d467182290c121f3403a8073117a083c3aa853908f20b8439383430fbe04341d881b68dd7308c6248ad109fe1baa42dcc01190e314442d8c2c935f04ec7c3484b8276269c0e6884b0192245e84c81c6909702b448b884a90a7015442949a9940615d450b484b80aa212a4d3d1a11255268e4fb89fb0ffe1eec3f089db135e26ac4d189a908c6269c82089a8944f02442318dea9443210c41886de942b13b432246098d160914304894e941f2df46074a0d96ee2dc46f38b9490c7218c40e905710151bde611899116921bdc6244a07966a22b44a249fb939e1a524f3c5ed0bde289a365ca07145227ec51786cb141d26561298cd71a691f6e2f6911f0fb5263e6c38c22931b25f46118a2b1322320c6248b49048a0c1c456837315a21e943aa834292fb25f459a8689169d25f6345868d189925c653e8a6f149a2a845438aa3080e1a2c4afc4ff13cd140e34a87ff0ffa1eec3aa850312bd163634a87ff0ffa1f3c3d3858d12e229b472684790bda2a7a4b8c229129e25244ca8c651c3a309a2c6c9710b1a29e24b8cc3512e2140423c8e1d131a263a4b8c12b12f916366098bdd12e230245ba858d184128066168c8d157630024e7c6af139d27e622885e293832e6c5888a0116fd26266418c49169221d412281531f85140e4c486af152a2a0c524850314a9262634a87ff0f9e08a44a789491ed118ce7418c61172a065c4c842af96d641fc4c48229055d15de31989c1045215dc2b78a8293ef15dc2b78a0c92bf1abc4af49dba3de1abc51089f913b627dc50a42d799ca095416b83e096fb101c5f34a7584522df42fc4a6d94da237453a4b7d929e259a27bc4f720b128060a982451c0526264c489b08acb28045118a110aca282250fc6af142f287c4fc88dd1405262650d8a35123a28444e989e119f627f2034c24502a601a24c3c987152d18ce4e086af0c6625243e6853917c615bc5418b7d13ee30ca319c56f18850abe1578b6b20fe261c84789891eb21d5450b8b3d18ce2e2461d83070d1618ca50bc5390f62285c4fb8b251d362f9a50bcb111d362dfa4c4cb9f18a22d4c4cc8ced18d5261e6228b8f18ba31f44c48a1717e90abe33d86950ffe1abc3e787bb12be2524157495f97e230fc6388c57171a257c4c3508f943628444e9891d19da27824afc19712bd36260e68d89038d3e163468f8489c3138424f4ac7958e311228cc26b09661462722ce450a49423649485e29ea746447a9508ba32e117c74b80dd0292108a5ddc407177521d643a8c86a0ff2fe46438b9513222d246308a9b19f631227d8cff514b63b5a58aca7d17be02444bb45f98bf222742f58c8c90b717ac27f885a961f2c3c58a4ad195a2312219dc33b0bcd3e1e400844b10153a0e6398c6118923a0c5a44ef1819206aa76ecedd1f0e3bc40b48fb0a0f300ec8ef5077815203ec59445198be2146261acf651869400609a813d0cee00cc1fa9000925b080449649ed93da126a6c4c057157d2e1634088dc925b07d449649618aea14045c241f783ee2584100898896532a2c59447f7899a177a104c507041236243fb496183ee2582838c61709da31026a1c4071a86382a835cb9516921c346245065859a038282bc4151b11173626685cca0a331540a98b5689ef13dc2f35001827a2eba43acb9504e22a6a1b8c87506e2108a55fc1cd015a032484c48f9985a2afc5bb415d82ba23e27bacbd30d5a3242712d1bf0555365e3568c8a978f364c3568a6901222ea20fbc1f703ea2f1a480c9011fad33e69138c6298d3414422c4c4f98aa30c437b899c8b8336a416cc6a905b1143e6cb842288eb143c23a85c082bb057463485a1189d23e60ae8c7a85a3427416888f90b4231525f1c56f0aee2f8a457c6a91c4915862ad84410ac1092e7ba8231046622ba0e9cf2f12a107460e881d303fa33e41254fa7a0ce1cf40178e948b7b16fc2de89d09d9f3b3412c8ece8a2f145c5114fa585ae0d3a7a0c6ab16853cae1bb838b1395))) (q (ReplayFast.packedGroup 6 0x151435487e502e21abc2d187d70b6a47e45c845a38d5e1f944218c7a8b1b158c4674021804244d46c681718d52008489a8545239a05c22bbc5790bcd05c62c687e502e22f842bb87d70b6a04b418f457790862ffa0b8c58d02e233dc5b78407025a2ee20b8c58d0fca15dc2af87ff0b461f5c2da83190c9605c434a457794fe101c2bb85fa8b9715d41a145a38bf6168c2038a0a8b5326fc18f45a390f6101c3f9458d938a2b6c5238acd080e21ec2bbc7d50b3615d4290c4070a4223722a2d0430d5200848e6913515f20cc66128fb90661147e35788dd0d022d12236c3e51b82370c39f42d7949e29c453f827d8aea2e12039c4070bf5008603980210d5209f40688fd1005d09f6521824f8d5e3ccc6c68c7b021b1f943e04073a39a008657280210d5201cc4d48a2d141627fc2b888dc80e700845da80210d522b94086904280432b9401086a9145a282c03989fe80431aa401081719ffe1962086c6950ffe1f3c0b8810d17fd008601080d10d5200bc57286950ffe1f3c3fe87550cee3ffc27a85e30d223dbc4a181e9024609f419781312136426433985b90bd2301c1d3824f02e217dc1148a70849f2d2c5cb8307049d09f67b7894303d22b9434a87fd0eaa0c0443985b9180e0e9c1278171164e2dcc3868be8849f2d2c43f8c4a80430084127802115ca287c01086a90d5e3ccc6c682d71531093e2a28a43049e26ec3548f930fca210a127c6a91f262b14421402195ca16341c980210e0e158c34a87ff049e167c6e3424f8f761e9c3e786a90fe61b9413e8c630abe2a42010c577072611b4127857d08ae0f7c8a3802088db0e4c3548fb91f3e2b540a1900d10863e543eb851f0b6a25e4597882915b5093e0a1839315ca1a548078fa90ffe24d423686f30f9e08b44a7824e8b1b13d47948dc70b720e4c0688ad68aef16341c481630aed16367ff8bb50aef100c57286950ffe410c3e78809168217ec502822914f515b627a91b88a8b1f5c2da86a91eee3e746c68ee12085149e8ff85e080eb014c03a45038d5226b2260c57f1c251086070894309ca178c2dc842088fb3cec405881d07e63fd2210d0ef07df3c0c5194331825a0cc21e1c5cb2202133432243b183da32ca1c4c44b0bb90e0e0c68510868704bc198c94d1a6e1a52187c7230e9d0b5e34088071c550abe1ba8aaa85130e2c4da424f8d522712121ce731fe908361c1905a831713043fb40b183d2038203ace2505e6032c144406987120e2c4fa402f8d520e1c01786a900d201d4058818b14e22c9c5f086810aea1a543ff87cf129e2ffa0c5c06901621aa40c78681031601cc5b7418f928e2cbc0bac1750aea191c46e418b8afa30dc35484f50d02094c0b88f9f031615d44bc418b8bd6062c0ba8a7e831709142f58229012218246718f5b084201c4469845882e3237434a904b0fe502c63549043169631644c98c250d023ee434a87ff025618843d381c11c3a06344108c6280eb00bc35486af016201d48e68f32816347345fb4075820e1aa42bd80690d5e01d48e68a9918f60b5c11485eb048a4014124826d030e3f9203ac57b208631645cb899309ea255c69388190bca1f246318ea7110a3222034c6a90d5e289451689ff13aa1a040348a0b00e715d446e4069923e27fc4d9809109ea15f44f189571a4e20642f287c9143a3a9c4428a36805f00bc3388301061a0c3c034807300ea05840c5836506621c7c8c780b1031e0dcc59a8945149a2c9459686c10452101c0b88fc0831f24744fe8a0913622b7c20380911e8d062e0c7820d02c2090c12782af149a274c592818b0452101c76a42af855e25ec5f38a871422283c114809102563b542928e450c9a1b348b342af855e1e944568bbb12d90abe3aa887e849f25dc5ef8a7d14122b3c319822901221d5c7df8f3f0c46093c8ec82991f76098476d4243984631244c8906b0db622b2106cfe10d460ecc37b8b35164a2cb454084ff080e11f42f58b4e831f2c445ca8b7716fe29645b889e10452101c0b086cb02a6234c7e0418b940e2cb203ac07300d200bc187830d0ce201d47eb81610d56410c6eb8467158e2d0c511822920f63eea058cb4906e628aa03ac02f061a19c47eb8d5e80e701a4017830f06022e8c4ce8c05154e28e4048807302c20abc8c789f711a620042bb407398aa30c427f8b570d1a241c4ce905106e6313c09588ad0ad21e943d787550f6211e42d185a904860d0c2a283ef0316070410684b500e601d40c74069805e02c403483958d520e1e1c5837713a901a61868253061e0584180867100d209ac093867b0d521964293908b0b1901a633d80690d52196434a87ff0f9e1e9c3f988dd12de22b45f4410d929e29c2034c6a9184a32145168c4b132601a45a540b1805e19c41868fd71ef20c3c0b0825301620c8c4e786af0d523ccc63d8a251126311a058c161100206c435486af20863ccc6c78f2f1722317c54c8c47032e140a017c10d11ce00bc00c802d065e044c1ca838701621b2c33b869104a626341d88b5904ae09d41148778872b0cbc1b783950786044c58e8fc920a200640588bc71ecd0e1e47f86ef227a032c409402f91ce043400c802f065e0ca4093802d0d220d9433d86770a4e15b42f88651070e1aa432c858c8fe730ac61287f31415239e495810c8c67303c79a8b2c855f26746028aa720a2) (q (ReplayFast.packedGroup 6 0x43ac0c242af8aea3a420c5c2890315093e6ba9098831704340c582af049d11e6225845116bd0abe05381c905f24a1c3e988e4849f0abc12744678cbe4202200d067086e126a1f7c61701be0f6c8eb8a1485b3367c6ad816f19710b5e0898ebe85a7175c49f42c9814e07240f4861b11fa2ef42c988e507c20b4c27042af821a09f61c983fe849300c46a74151a41a05449054233882210040e3418f92860fbc84c418ba1c205d611b8020821b1aa41c3810c829f2f544fa894f14d5043608381750d5204343408f31201219ea086c175031e186c354810d0d5e3ccc51282f909da1fbc30e8c7b0fb62d1a086c175031e186c08686770d52053c0c584190491062e30d8677102a412447b8767059213ac11987ef10062a2c34a85630cb237cc0c58fa70e4245ec446414f829e266a0c7c10d0d5205d40c7827d0d5e262c7998a99144a203c34f8ec517223d4c3e6427d968e063e08681750cee185c4078713031e40e42258a3a831f19ac83b805300aa0cba086c6a9021a063c13e86af1e66163c512427d8d52063c28f426d8e3a1f7a0c7c175031e19d408686a904da186c34e8815055e09f418186811196088c33a861b0d3a17b417c823323fa22243a7847b0c3a09bc6a584031add09f633a861b0d3a009440a8b13128e09f459f42af804a24f455c8aef04fb065c3af426d84da043435482d7149e32bc589426d82ea04343548a470c2e13bc55c8271138a2b1445e8e4910b5063e0c7810d04da2dbc35482af08ce262a136cad3031f09b40c7810d0d522cbc2c78a0a84db063c08686a904da0b644a3426d8d52119c13e418f8d522b6c0ba86a9021a299c0c782331006205a0c7c57509de185c136869515de1ffc0c784738c3a297a233c3030d0217b48a283430e9e1d242c3851d08f10cc630d82f909da156216cc58f123d0b5e181858f1e2a26ca086c6a902ea043430d82d7133619d40a7cba10d3a20540a7819718d90b5e58086a9185e172c4cd42af928e3ddc1a18b2e84fb172c597426d95b61a543ff87a7137e4222127c6a9049d04363548b0116aa04346474249a0922112119c61b05f213bc2ac418f89de3ca43ac86170f7219144eb847313a105d60ba818f05b105d60c78d5f02ea063c4e7417582ea063c0178223046608c430c82f90d521774887846717b22b943578f33168e28948318c7b0bda252412282490b0e09b480e8803064e27ec0c08fa2846705d40c7802f1bc61aa45728cd704461abc7998d8f144a2a6463d80910bd6210c12282490b0e09b47b08803064e27ec0c08000831f063c795818f005e088c3548b270d02300c4a4858710061a542ba91cd17c1063e08386a9070e4734354818f005e088c11984f50fde187413e8a0b144230aa119c02f0d52063c11182d704fa30bc4bc894901221f5c2d6829704e22de20c7c39502ea00bc3548881055e08c41198901031d0abe1118b5512921f5c2d68947149e024414b8271162505d60ba82af066205d401782230a660c0c40686a917fd14ce3548b26866305d43548acc82eb1ac40ba8aa902ea1aa401782230662151458f433192d205d6354820d0d5205d40178331046e0be41ab86190eea19a46d186b507750cc6017822306622cbc181880d185505d635486af15ea2bf401782230bd6210c3e68533046e13d417c86190c8a2acc58489c4805f00bc0ba8d0480eb01d476945898b561622034c6a900d105d63548175005e01a2292c4070a4905d60ba802f0d6235da0bac5a902e9179611482968b5300bc2d14175805e258c0ba8bb28b47357c2bf88cf1abd1516181880d17a90abe157838106d6272a28fc6af15e900be0178021226a3e3a157c2af137100be017802108eb0d9459d402f80420a24068802e86f704b41bd402b805611d2250c367126506ee0f58544833f098428f4051a0b240d40c8804f003640cc335804d065e19a402883bb1a361bcc1438dbb1b961a5c00e8699094210fc6e98ceb0912067c6bd81bb12d609c44a545299da214a21a9c2c70d4903d607a83528a8b38cc8a3451f8952333a179c6a9137d0ba615281d98392073408a90ee8043008435480fd1e5a290c115817185e60c144658b468043168c354802102e207644f1891f0c3220ec3ba83570f6a45ac0cb8a1c83b300840ec817182e21aa407e82e913fe247c5058a37025e38641e78a8d0fad0ba628f896f17c2300c09785ed05d1147e1158315066230bc2f689bf05d10cc618a84070bf61f5c2da85a882e31aa407e8021145a05c40ec833085e71abc5c8424791fa0f5483241fd99a2390c1338dd881fb07f407e8fd30a8a44d433b86a90042186440a8a43048e15d428f8b2716e62fbc340830712c217ac5ff42478d5e307a07ec54503fa008441c883b111244d407e82d522320bcc00d8031048d0bce17986f5250d17765b7817513151516010817103fa008441d85450afe0cec40241fd9b1a07f42d1c171004115663f782258c3a1f420fec6a9159a24f457c89c5004205d456d81d98c320be4444883b0eea48e43da8f2104f103f641c883b11120be430c91350c8a03f4273843d08aa11442d1822506520cbc0e28b17250e07f413c919f05a60f2c3a9855900f207622d1c83b01fa02ac00d87f88a8b22240b884f50fde30dc88c42258c3208920b8c8fd0c3213d494385e31a2e1c843f740218042) (ReplayFast.packedGroup 6 0xcae5758cf882db329c7b9831302da05f476c43139ee63b2476542699f1a3be40b48fb484bf1714168903c847f4484218420ba03612d481140bd88b6248a034c069017a21041c588ea826341643b5909f06b502f609880bd00d20d9411f91351d16097c036413184d20d9405e820b0eda0c2c848813106ba197c33b80690a3e0f7c1df833f07fa0d9482182f387ca0bf421042cda26a357a14cca2d0d5228aa105c20b04d301a411fcf1f14560e145e6420b817a0c2c1b2832d06ca0c4c034904284130bcc4b240bd9f1e02f209bc88b01c102f603480bd1455047e53e8a87125e0eac52c40bd86fe2bda034c11f017a00a400b836500d21db411c890d1072228a05ec0bd023e0d9414c825f041245043b69091026e049c25e868f023e0c2c33b806906ca06741ad835f04d210bc10590970e1243f48fe9059047d082e382871309fa0f3c166420986ca047c14c830b0412082c585420986ca047c05e829904be082405e829912ae15e4419850710320d9408f825f0d1e0c2c3b68f131452067474a835b09ee1c2473d8ec284bf1a3c18591351d1615f412f835b05a70efc7094299823e19dc034836506b20a648a0909105a6049c32f871306be09a419582cc885f0e145d8432b97664744287429986b202f41958069023e049c185867706ca10bc3b682310532197c30c836d0e261dd4720835f04d20b341e78bb2885f047c1858365239a2c2a195c11f06160d9419543bd842210ba1afc51913e50d6608f830b0cee0d9489a8e8b07be06ec1af865f0e550cb659d8b0a86270f7c1e083bf09810b361c28ba884d30e145eb4217870a2f4a05ecd5f023e0d9489a8e8b04d201b61668b3b04be0c2c347835b077e3a7c1af8159226a46ec89b82190cee08e465b8f13042e2db484c806d0f2610fc05e88e107c902f618586770fba1e3c2a9845880db3a7c241861720de2504070827700da09d419b84a500ca0af412880bd03a243ca166c30b0d1e0d7c1ad9135237644dc10c8abd0af6141c38d83bd167611f4514918f00620b32134c365023e44d48dd91370cee01a413491410262147c2c0816302be0c4c7ab8814862717141688fcd1e3909a659d9135226e0c2c7898b0b1c7241c46c78dd71b5202445a38ff51cee1714168843f08c63dc211fc0ad047d098e614812f132d047e1bc83651676047c03489c3148a08a41bc8365156e098c580411f86f20d9459d832d06fe047a131c31307c9047e1b2806906f208dc4d8822d04c62824096811f07ca0f7c16f8268823f047c48e426380d226c411683650cea047c48e82630e0d047e08f89b0865b01a41bf8950823f28d408f89e084d327841d3826884c70f9422b863f04c509060ff824085a70c2c1699091053208c43b642d386160d64169832d23420d7686390a322520d7406d815e86b30c2c3b69091026e04c40ce90c685a712cc14cc299217e3604863429986ba0d6c90c889e84d30a64313426584a20cdc12b82d3071d098e12b869c84bf0f040ad835884b7096c131825f1dfd096e132825b04d23c3214cc74f0e9204248c882991e72482a26bc6ab174510762bd84d7027304e420e83ba8a3f0f041ef43b1a1fe0ec419c451d9f02149208fc22d023d143e8d28bb689c32bcc5298ad887ab0884712433b9cca324219cc5090a1d01a619d80690052005c11c83390a3a01a219cc8fd0eb200ba189c2df117901a63498068859b3a54761406980d20cec7c7913522b64684185867709c20d94166831316160f9438383df0afa0f048638a330cbe1cb2189c33b00d213847c79135043208e410b915b23420d948dd830b0afe0ce439d851e859b44d410c8239042e456c8d08365061619dc34b87910626198c28f857f16160f9416683d513a1147e2938359077e0f04709409f89f6185c04f84708a3b0e2c41f42a38c360a8c017433b86ca2cec03442e987ca0f7c28f82e912820a848ea81c8841318643b682312122229449385791a7e1dd4104833b16c2000c8f390fa897b1a3c3b682310616186427a842f06be0d6c0ad83c6885f02fc48d86448837029420d8b6284171a3c1858329046242441358abd0416428c1af43bd8af6218c283830b0652016433b8ae720ae12f42179061077a416463444e18d5243d226ecd25193234741398d2089af2b245d7440181fa041a1f7c74b0ec20542173c0fd1ac5062e0518d0e81fb0e540c58315021a06d417388fd013a3ffc27a867b0bc63ecc34a87ff0ffa0ffc7b787cf0f4e1ec410180fd04462d741938949039a1384056836d0a39080e27a85cf0cee0f342418617101e1c4c2388191066e094405e81d104061c5426e42e7831619dc08682e70ac60fbc09d8fd3227e0bbc21881cd109619a437343ef976a0b9e0c5810d05ce242409d8fd31f3219ec4fd87ff0f9e0bbc111832102761dcc2fd80d3080614246618a5485df185c20c8c5a85cf062c18a810d05ce03f411186a915ca27ec3ff87cf10863bea173c4ed0c2e203c19f904f08ce03447b782e70446014419c827b0b0211e4220844b23423c4c1f7849b219624a46b542e78cd6185c2768483065e1bbc19c83370802160422582ef0a6a0b9c1f484a91706455405e879f09ad147e33b8697102a1b9c1518edf0399147628e852116462f943f58bea8a3b2cac60687eb182913866178521180511ee053861b11ee))))) (q (q (q (ReplayFast.packedGroup 6 0x121421a40d98202407c81184ab07423d8407c84c71e1e01847fb8101203e12ac071879b0de2061c3098fdd01b24082263c101203e10e607184da87430e847fb4435886e40621d0c07d0202407c81184ab0742131c00243a18202407c071879b09aa122c80c8435204210e41d044c780c2110c78744b39f4240740da81b91fba045464d4473913e3f12215c61302f2152c6ce8fa082030404228902087b33c3c7fb861302f23e8444f85350a9a10ac80d410182023fdc1d0c1871e1d0e7e44f8fa08677061c81041959fee3c3c3098179032a3e8218cc22d08e5044608891f8861f0c14116894904e222f446587cd05be0d948c8919307b903560e5826f01a90bd60c4872511c90ab65a686e884c7000c76190ab2306085e034827a83830744128415182a228c2051c0a31ee905460518216824b3bcc34e40a397360ab40a88c29191a320c0e087631022098c57d8677192204945a783b30d0e028c30c917523d218343538585102a319a131cc83191a0544156845b05ea028c2f68125169e0c1c1878403197e1e6413186b8861f04945a783691efd0ab60a88c291906323405182f90c3207043cb87e30fbe1844137861d055a1fbc04684ed17fa32fc24641c1814618642f68125169e0c1c0e08afb19221a1c31d85012266319a0e0c74d024a2d3c2508a3082a344ac8e68c7881470cec0518125169e070457d83031906414c646815104c612ca0a8cc8d0382320c5508125169e2bec181830f189a21dc633815117350c3e40c85491a7d0bce15a80f48383320c051839f1541028e19d88cf191a07040938aa10676028c57d8125013a30a46488b4f0afa313442487a5232204745cd41c181462bec5188125169e2a8419d831906e632440e681c70096035c0b6857d189a32345cd81a5860e04741d987630c5a21fa051c33b15420694051874923222a84646830f1735028e0928b4f0606028a0d2c1a5189a0c546418125169e0c0c55083691dc21d243aa862b10fd069618a8c8320a62a8419d81c1034a1d3c136c5870bf1069609281a5169d07062018d3f197d06967158a3082a32a841388afb060614242f690531cb21d8c3f1826d0a21049609288f502a22bec89b838d226a0cec17483df0a3e0efc18c82f282a33244732806917360c140d28c2902a2319c2b6898518990546092806902a22e6c906874921060c540d28c2911ea26042808563181617842df859f1c26162c1df818d0a6506965cd81251b422bec1828069190632340d28a3082a30cec0939137233a30a40a881c118ce15fc40541c1824a071c0c68819189a14140e0858a82a3049c89b812517362bec18280690f7a1f0c3a685fd02a20e9c5188e870a2907062d58c90824b2e6c4cb812517fa0f6457d8305098e0e843a491910ea2165c0e0819718ce06340348c910d5631e44108c4d130a473461444c7932e0f640948afa87430e845508b9b07b22bec18280691d0e28c21d0cb9b07b22bec182812517fa265c0348129241a1d243a891910b2e07040c6819718ce0d5c6148b0d189a208419d41c1874207021ecc3d9071a2cea1eccc9115421aac63c839f19050bd61158a30824b2e6c64683d91542049457d82f500d228c435f85ed19050f661ec928685eb323430e82f5154213b43f742f599222e6c034827105ea47e43a486a11afd0bd61138a30824b0e3433b83d905ea32345cd8069024a2a84138855287b30efc1e082f5191a2e6c03488f50c2e13cc1ec8aa104e2131c32283db1c2a154e70b8712898f2a2c8eb84c713ad0f661e088f5077e13cc1d38997173601a443788890fde03841118721098e0f648d98afb0cee0e3490f871287b306340cb83d918cd0bd66468b9b11ea09bc2a28afb05ea0e9c1e083bf21a21c3c27987650fde165430e8f4d19050bd630b855305ea0b5450a4553a50e0a122a2c38d226a084c91b90d307c507060e080910a2b4a1c550439f932e0e7c28a8bfc873f28c4114839f191914564cb86770c2e203c38989c718ce45ac0cb8b9a873f233c8e685630a2a30a218cc1b509d6080c2f140a39462089c18c8e2b00d2028a187c30504e2466c1cf818d074e0c3a299cafb061f0f841ef81c7024e0724046836505be0be45188aa1044e0c3c18f45278d161a0c5ab438187022ab21bac36706ea2b8a1b5ca1106d626f2290c3eb091210b430080948a3314ac85e450d8b061712215c717085640dc301901889fb3c642608ee3209a2912260ca2b1dc62a6a25ecd45241912ce6fb831c893b14142d5876e88fb0ecc39343b987660ee2239c83d23f1064e113819284b30adc12c8bf288e31b8429885b086df01a44e4836e885f1db485e4421839a072408a915e879f26845908ac3044e298a1d5c54d02c10e16335832e84b7096c45f432b901610c41e9850d1b110b26301902c84fb0cac5758c4a8147028c13e80a70392342c0f48a3284fb028c1648d0a81472d245ab8a4d01462cb41c286770d5609f45a140a381463d021c2c37f0d562d0c5a98b1109de1c4c4328d0b0c2e09c434b8563167a11c47bd808d08060a5c24d873308b614e43ef437f8452274a1aec4ef0c2e11cc322424f845a0c142f6818d2212466c72c87628147028c27781c906ba12742f181e9098a164c127435d81460734277852b0bcd028e82a80a7014643121acc27b11550cb625384850d8d) (q (ReplayFast.packedGroup 6 0x3e28d901b07d200f480b81d701da01840388717001e15fc3c08789007e2b7424086d70426103c03b822b2005024e80b8fdd041601846f68def0a6a151c2a791f5001d015e0158071030e4084004820b0016408c0eb81791f42184c08980ed00c206540af868f0a6a151c02b8f6100a6024c2bd8eb68127021480d8ded1bde0ca410a888f0e0a0a844389011202a406404b8a1880af044c0af8f5100ae15ec55e40578af6050a020cabd028500ae038818720420024105800b2046075c0bc8fa10c26044c07681e514ae3d8401581b5035500ae87f85470a6a035c80d8113006e00ac80e80410a32406489684891665010629a868f010e406c6f68def0652085402c88710e0a40641458b390e2d00ae87f854701ae1a3c04381131bda37bc52d8769065201f487f853503ca044c03080050a32406438b878122aa45f48ac80eb05662f4480f400b80e2061c81080092046075c0bc8fa10c26044c0768061000a37b46f786710cca19bc0058f6100fa00dc02b833306a20c4418590170a32406404a901b041602640208fdd010e209c3d181e521fe1eb40da802b17a214d40498769203e31dc3c54041a046075c07681b90081026606d82b31132456429a8097a2aa1c5a020c18d202e00dc81180610082024c021d011057e010a049c07d05064464145902501260b1c92140958a9a43fc7ee81b90a42457480e405780163d8403881872042002481181d702f23e84309811301da065485280d722960eac06d8fdd0a6a406c10581b900833f7480b80572032016c2958145064a400c02089372021015e7ee9017006e01f481180610a421c5c80e915523e6456480882b9058e40546d59024801719bc3328071030e4084004902303ae05e47d08613022603b40308ded1bde014c00581eb03ca3f7402b914b075602542bd8116812b082c80d853500fe405c02980851bda37bc0da800f043e00cc1f3842522aa456415c82c7202a18d4812400fa03640443b891f3001e4554212405783ca3f7403f81eb202e036c02980852046075c089833306220c2c5a6815b027e0f9c0da8371007e404415f839b00862dec2c2901d07f2406c10586c880870e6c03f8099073601fc0d181db0dfe16ba01fd01705060a2c14e829f202a0f8c12d83d1018627ac2d089e88017014c042866f0cca00243098ded1bde065444c835106220ab429a854d202e295c1f3901b04163f7403f842522aa47cc8ac9011058e4464812400789161b6407540059fee001478780570675001600284432035001607c8f6100ae40840028101203e010c80c80070906121c8a7901c800f040480f84a91fee03e47b080572042001406487190f3e1e748aa8dcf22fa00fc7d0800b000e109429a853b08e5002e07c8f611fee00fc7d080e30192025400581b50372160c0d68fdc80873fdc07c8f610202407c071848b00861c643cf879d22aa1dec8be912f10d6011c04a8fc50a363e840da8cba80af115c00480048017038c064803f012a234425940099fee10ac7874005800a040480f90230bae3fda002d02301b2406c0058f611fee01f40338101203e12ac07181d7001200148ac879b00ae1354787848b089e4062004c0090202407c25580a11e1e03fc80a82b52022131c3cf879d22aa373c8be8097203a0fb4243912d085a11a42a08fdd0b06209c7e240978202407c06280970e4a400a062c48309161f2c1f990188143040480f84ab01c6015c3cf84da80af01c4080901f019203146f68def22aa061c3098179032a40847d08113113e14d4347854711922e0c80c83e70a561da42174009a04a015c80a80ff1e1e3fdc0338101203e032405086c50f3e1e6c08c87c50c52002430981790a6a0e7a08cc0c922aa244423585351f8a05e41cf40a19e1e3fdc0eb807d0202407c25580e3019245648aa81872042112c1ec405780fa019c080901f057603d47fb400b81b2406c03390230202407c07d90151fee002c80e808300ae409415d80f480af40741f68ff701f6405407c8f0f00ce040480f90230c3a028402b9018814312ac01e832d090a24543cf879d0236099c3bd8dcf056a103442d82c080af40740418ff701f640540338101203e015c179901080af015c07d80f90202407c0508119053e32da08ccf0f04b641e4801400b8016028636b85310141002e080901f0956038c00584da8143040480f84ab0871002e7fb80f900ce040480f84ab01c61e7c3cd915501420014378800b0c263f74212853521fd028607d9015019a0aec15a90252022028422f80312231028607d9015056a404415d902501f23c3c08080a1203d0366080901f204612ac06c83a1203a0fe408c8f6101f203ec787901505760ad4263902520221e7c3e591950143028424a87392032096c1264119a046040480f84ab02321b8429884c68233408c06c83a1203a0fe406283eb1e1e03fc80a8ff705760ad481290110f96120c8338097007e400c7d0811904263db21f5cff707d605e47d043eb9fee01c406484348743040480f84ab01920e843cf879d232a1dec6e7917d07d6405407d80ff1ec23fdc7878487007e3e8421ac1870c2640842a6889e87d7040480f82b905760ad480b83eb1ec210d433380eb0b0616140da903f1fb90fae07c8f0f0202407c21b9019007a121412683eb05821034133885a8743040480f80e309aa) (ReplayFast.packedGroup 6 0x1c6c2bd8ce7082a04dc34b843f00061a5c34781391836157426481ef086608ba09cc05d0d1e01a40ac837d069204c209bc0750cea0dc4673868f0a0e0fd203ac3710d1e141c33a80750052021451790330ce501d603a8ce7082a141c09c8f9902663f1c09b868f00d219d4019815b247208741cb86991cd209ea0adc50719ce15ec1b980751f8e04dc1b8868f1e461c6c03a8ce7229e141c09c84151f3204cc0198fc7026e15ec1b8868f00d219d40ad819504421a3c04b91e7229906561be80030e12194a03acf99026e15ec38d8507078a38bc20a813f0eda065434786990d2e01d47128e7f04fe000c88583491835065638d83710d1e141c33a873b0c320dda09bcf990cea04dc34783710a0e1cec5179135099606541108888826f44d42bd871b0d1e01a428386990d2e022421883c51c5e39fc09f80030266345c1e083bf026e3b04329837d8d2e0df41f98e9486fb09ec86c8002827f0cec09f43778be21bac00d83d486e710dc49843718cd61cc21b4c3e11abd0d4640c91371abd0cee0ac868f089610dc2894339a3f23422196c93907c90ca66948d2b0d390c960a1831b832210820b6c14502d90afe705864d0a49010615f804115c10afe11582be8623064437682b085e7336c24842c787660f22121c031048609aa160c4071daa149215fc22715090ab645791cd1fa90a9e9068d08853b0c6c580406b80d63b3c13382611f210a2612282148507141c32b41819fe23bb40c08f8284b724b4411892484b304b428e424f92922c02126c06907022cd2121ceeb1b6d087e2f584a1045620f210ac9950009083633b8507042a4002105c06916a107ae8678a4b0475076e545905883af013427b41c5813a0a9a0dcc617147506b601d86cf04b106ae83e8b428347253c4188606832b141c20e417d8eaa1f3208fc11f148905464b2810d126903565bf8153162100062bf80d51cee0d5c000880f135e15fc2bd8da91bae363c0488509082e25448218229168e17b46af89a70762459c22d8deb080620047fa80311e260a1c89a8f3f1eba414413886ab171d00062bf90430afe2d1c6c683571bae15ec0008d8f1ed6170c19c824f09ae2e3a000c57f06ae15ec0da800120e227bc4878a57067100066c68129036a0d5c6eb8509082e36a40488243000103160628a4c81ab160c2bf857b02a241c406a817d15e6064416885c5071e0cfa0bec57b0afe054406a81af18fa05f4622845b19021a140d1849c81ab06bc22d857b0d56035462a8eab1d35035635590710afe03540158d8d1abe2d5c19f838d032209ea06ac6ab035e116c2bd831518aa035482087bd174628e43a691f90456322a0a8c57f168e15fc2bd815117ea05f40ca41a3860a2e3a0cacc451902162430f80a282fb15fc2f68c7282a315ec3558c550d561acc2bf815117b616843558d8d1b5223143de86250c5e3a6c5ab91350446252464541518b421aac359857f062a2f6c6d48463118a1ef43df8c8b174618bc2ca87df060a3a6c13790b301aa26dc444411b80d203f41b741199b4203f208bc6df10622d0207cc069146a03e4580410f8c86178a080c5cd22a6191207cc36716a503ce33f8ae881db1a3c04b40eb95aa28b454e822715f1036627e8dc0818b0dfc5a44097872e0d6a015c02b06e601a404b8a4d1692028c4a787cd0a720314588901316a5025e23a836e8057278405080c5005601a406c80971456274c3438677060e254440a8a1b0146065c2f591e90ec618ec28091cd141100ae0508699162e28ac03489d3018a26c451a85ed13c200ac30f815081b30dbc03483650d560ffc51140c5818a0dcc51c40d78446216a06ac069041a2d5a062c069070e2d5a061c9651e6d0286034828921ee01a414489c306d2274a04cc0690729025e04b837706e6247204bc069128a0e2c489409583de0f2a049c04b0841014e0298115038a04fa02bc6ad177d011605380d5116d010e2f7861f005501064de8229147d00fe4d88a3513c213f460e89c2805709c418383b8801f19f4293400b87fa012a004c56b09c100167fb800500123c3c0058fc502ce1bbc7d0400b80123c3c0058fa102fa115c810400b80123c3c0028652801301c40bc81870c263e8481081130012408c005854d02be43fc06e8fdd07e2457480c901d087616143ae901e8017002c03881872042002481181791f42184c08980ed2036082c0158fdd00ae003c020851b0a5632cc80c803d07d200fc09f8e7300a63d840dc85210b4e122c80e848308ba407a01fc03d03d6405c7ee807f03ae044c07680610652088c01f8975148248dc7b0828b057e06e4954403f87d200f403f81d701da018480a82b901e645643bb9155081e109421385350a7a14fc0b0882506660e64022400f83d6036c105902303ae03b403081b5001e0ca409d803f0126160201fc1b5202e3f7403f85cf07be0724557901507a21be2007c1eb036a036c81181d7022603b428c901901260584199837d06b63c1433c8eb91fba082c81181c90a3606d40f5901701b6406c0eb80ed00c201c4007853d008600fc1f4803d03d6405c06e807f03ae03b403080710426025421380970da201dc12d829d1481025e1099003040a00c41f4901700fe120423b886b081e043c24185f308ca2334307901d202a0f8c93d40958f024554240915910d60ae424188cd2029))) (q (ReplayFast.packedGroup 6 0xbf40548185004205ea16bc6750cee43fc16b41e59972367c33a869b0cee0b640bc81e50652044c17a43399b3e1a6c65c82d902f2227c19441579b2a19dc1c9867502f2066c68c81e502ae0bd217fc19b02f2227c68c42e78cee0e5c6cf91d302f20b6444f91dc858b040c72742c385a20b9c13e42018cee02820eac789070d066e33a867702f205bc68682f31a99036633b823701b1040e58e82e7075103fe33a83ad01e629da05ac4510896110472a8e5b1756394a03ec07d01fe066c0de86550cea19dc32d8643089e18e411b845708861574329810306ce02d48c58f8b073e024c0bdc0a309fa259470f41038cee08dc7c7817b01eb13f468c40f187b60d8c1c9407d833601f41b781bd0cee08dc8d791d3072e13f41e780f10206367c0b781870402356c72f893f0a96178a078c6550cba0bfc1ad810680fb19dc05081bd046e066c16f86550cba0ce403e84fd195236d46e0806107b636541b18dc5030e0b0c6ec854b1bba03d46df407d837a066c33b80a1046e0b7c1cf848303aa32a46da8dbf1b82018431c80f107b637846ca8dc5058a01f20eac1bd0cee083203ec1d500f90ce633b80a1046e0e4c6e082cb841a13f212accad198a180c66c419b83360e9448d82cb0cea19dc12a912700d2006c0168145067232e41a68c9d0a86329219cc57d00d206f41d881710ffe1d2c33b8338876301a40de867709fa370468c817902d20eae1a68d48874b0b2c0b6c6750cee0954893801b005a0e941a6816c874b01a433a8677028a0d9a0dcc0a70d2e11e40dc43418d0a0ecc1a043a383aa0e2a1d0cb0d17290e7e7c7817486731abc49f8339160d0a8e8e491cb0546022217dca390452322a16ac2fb236102ae7929119003602ac09c42d38d561abc51c422f85aa347c318420d8d5203aa0b8c6a90d621abc0b88bc902e208348e6895c841b1ac403486a902e208bc34a4171874205c441c820d09f613a41109286841b1fbc943833d0bc505c61d0839f0afa01a4354820d073e0e84169868f074a1c1c7308865005e0e8c10c81710a0e28a21d2c069071a05d407582371bb6376438942d380d2158c169838d10ca05d2169c56310ca1c1c3c6819905a620bc482885f112222d2169c56310ca1c1c1d2913905a60f721d2c4f5005e01a42de8cf102e205d21d1c06902e90e8635786a907422a64079904287430e7c35780690d520e8434a867d18f50e8603a82ae873f0ab403487870d2908be33e8bd4841b1abc35880690d5234245b4822f1572083434a867d173908361859137226a0e3444d80690ac61c1c1d0868f237605c413d820c845f1aa45cb822f073e0e862b78b80873f1abc7ff8d08845f1aa4117822b13c501f603e872e86a701f41a9414d80fa05321cdc07d0df903d603e80f4873301f4898439580fa236a1c5c07d21e50e1e03e92ca870301f4305437f80fa4562009c07d00250df603e90c086ef01f488e437580fa430a1b3c3671cbd096e6008a6f04e22dc20fbc1f704b603cc5e1435f9ca20d7a08bc61f022d0dce1c5802a86e31aac0cc436b8d5a06620fcc2451f85073e06580cd166d066663781cf15de2f043578c5f18c603f4034913504460dac2c388030b1a06620e7cc6303f22a440e780f30abe1ffc7ff8199239a19620fccc6303f2073c5e080fd06e21ffc0cc85750ade306403a8c3c86e31f3c1b5c94918d90a460c18d32851f0a3c14882931c210a3e6dc828f1b790d9e0c18d2885eb3afc0a1423d89220c9c11e42a7869a452214dca1b00d22cf41b38aec849b09341ba836a849b01a412689cc816312fc05842839a7a32640bb8d0c84ff0a1414380cb1af909a64a780a2808b049c02242039e96331a0b8c30b071a1a3c7458e5681070be417a87ee81032b2c49d8091148901f603e86b1010201f4354886d109a05c41158082810305c4040807d0d5201f407e91350446020e041890282e301f435488ee8107252440d87e8810301f435488a880fb01f445086ad121501fe87c8287061a0cba03ec8e9010223ec3f487e70bfa01f442c807f112901f63f487e70b5a01f4423408191d2211c47d87e90fce16b403e861910b101f603e80810bc901fe041807f00fa020468083a3074a21a41d383070cee21f440a838d0eda44dc6fd83dd12ea0a6c7a7408391f6020c43488e90fd21f9c2fe8d011129020e1018171010601f404e847b117222c447d827f0f2a123420388e8840705c447d8859108e09a4434809d117209fc3e681b509ea23a42f18229198e080c458427f8a721fa4474426991d201f404087f082e3242c35588de8233473478080a281e709fc6c7811b1e0203cc0b881191abd05c6569822d101a1abc1828d0881e7357c3548171182209a407e80690d5e36346848c47045a03ca134c0fd00d205c41459135071a086465b86a918221abc6848c7f0b0236ba0b8c28b05ce358c0b89135043208e4014826882e31aa4173806915a608b40b8427f8d5e1aa40da810d00d20a2c51288e31abe31fc34f8587100609fc13482ad222a311a13fc6af0d5228940da810d18fe1a7c3eb85b500d22c1c85c8d0884d344d41c6806da2b601b2117c0690d2a2184323883c837f06fc381907484430efc4cf421d8c2e47ea0cac2a7160d056e58782688273492415841378e6215ec03a8ce70cbe141c2188437050501d6283837100ea) (q (ReplayFast.packedGroup 6 0x176426d419f804e38f40bf80770dae14c48a181771ad1044e0bb8d648083001c013869b03da155421e864506c20d52004c1771ac1001e0038451000e13d432a86750cb6067c2ab8163000e18dc75d819f1d3a12d40048e7903c6009c72182b9008203bc03080071d7a0d4c0ee8603007a38141cc9239019e0562004c65b0caa067c2ab800709ea044c0208061004e002431b81fd1d76390c74e8ebd097203bc15d82071ada15040f081d50e2d081e32d834910aa108c16141fd8cea058a004c65b0caa067c2ab8007022601040ee84f5004e19d42238565001238d41308dc9230637d20eec4471d19067e21e8006831319d433b81428227001c1008e630226367c27a84511cbe174c21e867516de397c73186550cb639542ab85371a5d044e01383e48083001c32a865b02260624668855b0081062600386750d6e044c003843b1945044e0038113029711446684113804e32d433a869b0cee060c64c81131d6e221c64a82b119520a4c27a8972808319d427a8162800f062400382011971001e0c4814b008232740038cd10a9a33140338ccd19aa12ac07b85350cee067c66088c922aa0e4c1a4834d03ba32f20cfc0070312112c66841898296001c013869b0c8a38f40c4819f0402009c33b81fd088210dc7218ebb1cbe3a342558393054e00f41a48e05040e39e20fec2010a6a009c32a865b0aae112c0fe8e551ca638b41f4803d0852099c1308dc1018200120fec0270cee0e4c1a4834d03fa3a0471a8e8f1cd637d425482b903c609841cd41fd804e00f40fe8ea11c6e39bc6fc84ab040f078c15c8261073107f601e8061004e12a446483e922aa10a40f281dd1c8e098470441e5804e37c41308e3083bb009c0f1839506fe0ae46f4419f8402009c71e85350cee3acc75a8e5b0a9a3a6425a844b07263a241a4834d0e2e39d470091550729062632a865b0ac1052e013814b1c7a018402080070cee196c10081891c86397c2ef8eb31d7635b44768393069a12ac87f8e791c0a108c0f182b905a209f413080f306f9062633a85e30b01052e0138041000e19d465a8ccd19aa327466880f70956110466280670402160487f8cb90b9e328447684db03ba32f43cd82b90701018e0138e3f196a059471d40418296195432d8561004e1a6c3228677008208dc031824d037a0624624867715c631444aa8b7e831346f430e86a9080205c4013869b10061f446294063804e1a6c3228677008209241aa823705160304003867500c63ad466a8e471d42382415b84a904c2067c3a381890bfe0a643698a08831319d433b8f8f0cfe1a543ff87cf0d52282c2ea8a2c80c7018c0f08541004e3a6471b8cc51bf203dc25582b704c20df2020c007004e1a6c3228677008206240bf9239089a0aac1658ddd0a8237320c4c6750532062450480a30bd61b4c4fe80a3004e1a6c322867703ca3aec6ee844b09fa02cc11782aa83cb1a2433a8a0909fe19dc4e180270d36191430e85410c0a0c144f041898cea2a4c33b8f8f0f0e0a642b38189005e178c01386771f1e1e1c34a87ff0f4e1a6c32280f3215e15441558403045e02ca0c4c0270bc603cc857818914c9010602081bd94262842020c02700c6001c34d864502fe48e422682ab02b2112c0208ca91baa37746de8db91b9a372471e81e1095628648aa88c8808319dc0204159804e07f2003c6550cea196c2b185df000e052c2ad816281ef009c07b4007804e056400380f79c7a03dc65a41599ad205640c18d3882b3044c33a8677217a009c33a869b0cee08044438eb71cb637547c582b1072e008427e40078cea19dc0ac8cd5193a12ac2e881831932044c85e81431d6e33040da8007192905660ac81bd0f3e46542b185df004e195433a86770cb608040b1855b0aae07947168367235a044c443803d02be37020f2c0270cee0e5c1c9834907c1056601385630bbe1a6c32286750cee391c6b8820102c6398c1c98183054e0ccc0ac8d411c1212440d68ddc837b174425584da82ff05fc0de8ca904c236d20dec267075d05fe0138cb51b7a09746f4417b8cee0b2a067c0270d3619dc10880ce82d3009c1478cf319d20a34677415f84ce448a0a8c1831a4903ee07d8e4a827333046628ca9040e32b207dc0271c6a38dc6de82071bd1039601380ef01ca33ca038c0711982012465440cf99ea08da03ec05d004e19d434d8677046e09241db841f092e04e2038c03d00763722013c071019e009c00b807d0cea19dc40f906902be051468a8c9902de3432078c5a5131d002633a867700121594578822b0b4a3122038c6750cee01c418d807101f601f407881511952055e6ca815705fd0546038867702a206f427e415180fa03ec33b80f1072e080401081510cea158c432816282a3083423c88511b5a334416b816f1ad903c6100807d01e103ee33a867702fe441a078c1e5067101c603886750cee050c104807d0cea326422b84551f6634f2038c0710cea19dc0a182010d3603c468a832902de0e4c1a68d0c81e3080433a867702a205a40bc83ab1b3d01c603886750cee050c03e80f101f616040b18dad02f234f2078c6550cba19dc0b580f1072d03ee33a86770286190c2f384410bc60e24100807d0d3607b48ff8339005a00641db918b02f60b3c266897f171603ec0c2802112ca03d20bdc6750cee050c100869b037a) (ReplayFast.packedGroup 6 0x2415880150cee03d200ac6750cee00d43548015137d00d633a8007006a00540c48d3d0d5211542f382ae806b115c00340158cea001c33b831a80130644003c035002a002401386550d3619dc32d80370c8a11442ae800706920e4a003c027000e00e41008e2c800f001c01a81ef004e1a6c32284bf09f221e4223808f001233146568cb11972330466c83731ef900e632a80150012196c013869b0c8a11442ae8035011e033c01c80d90402001201cc2011ccd00de003833d006b00d400a808f0cba19dc01b80ed06f2010201bc027006a38c40478df1056e32f407781e50cea19dc1e683dd05da1d048ca821b0efe00e46e282f31a5900d600a8fff0caa023c32e8677006a025c01383e0806b009c33b8fb70205005603c8015000e009c34d865b0c8a00dc1eb803503de173201bc08b004e1a6c3228015011e001c33b822f006a0b6c0f7872107960f1c19983cd006e0aac83686b509ba19d433b8208806f009c1f28677046e05ec0ab803c806b00d400380270d36023c32a865d0cee0f0c1f081ed06f20d8c1c882c4806b00d400385bb0402009c1f082e6806b001c013869b0c8a220c2e64015800e009c34d81e9002a164c0808007002a00d427a810a806b005401b91ab000e002401a8458806f001c00a8593098a118408540358afa042a00ac00703d2009c34d80370076191400a8105008e00d402e8071001200ec22c869b0936009c047817f1c7a01dc36b853100c6001c02c8535051619dc26c805302f6055c0b54059811e05fc145867700b2093450880211ca10166047817f000e152c10080b502f6066c6ca403b806e017401a8071011e05fc023800703d2021c004802709f213d427680b10c6e0acc8808535007609fc14583f701f500ee047817f0012009c072803b076a38dc6e6806119fd00d601b8047000e07a404780270cee08d411b84df051600d402c80bb08a201f42678e050306347205dc677046a001c013869b0c8a041400a405d806e001c013869b00b900ee047817f004e38ec6fe8dd11a060adc01d806185260fda023c037000e009c34d804700bb111c02e8644808f00240478cc9000e3304023817f0272336402ec4cd1b49011e0048cc5004e32d433b8235046e325426f828b01d21f1c24480590dba11c464c877b199a011c0a54037800e07a4004808f004e02fc19e8037196a33146568cc9197a019c15b84af007a18dc02e8ccd198203dc24283a3194900f6013869b19520aac0bd4037807a00dc030407d804e05447214037810e001c27c80b1056613b405d844509ea07a404780270cea1a6c33b807d19ea05fc01b849902d20fdc4d589a5136215c47214061807a001c34d80bf067a07a4013805d055601840bd8dbc80c3001c0f480370182018201bc039006e00ec6748a571a31030615b80270d360aac047817f1c7a063433b80770daa1d1417683cd06f21ac401f4061811e05fc6f88de5057236d401d828d07ed017601386750cee196c02e8249046e336c26f91ed014e459c84c403d80c200240478007017e0cf40f48027007a030471e845901ce03fc6fc8df51c0237c46fe84a9057212141c581df09b2354207fc67704c20adc267821b05161b5411b874505da0f340bd91ae81cf002422c808f000e02fc19e80271c7e38dc71a8e311c2238ec6f484a9057a12141c581df09b2355a060c637017d00f601c803d006e34c452b8cfc817f001c0f48087011e009c34d864509f202c416e80270d36191427a8007097e114404780090caa196c88085c90a6a15742c180bf019e03047088e291bca036625b82c88183009c34d8645088e023c0608e851c763abc6fe82611ef9033e0048e9d052210441008e548183009c34d8645088e023c1f6912d0f021e246e786d70d7a392c7498e0d007a086a05fc08f001233146648cb119b20954306846e811f02fc04780090caa196c03c80c104a600b439e40c188a2023a03cc4f5000e12fc013807906d102fe04784f5000e114405f910101b605b205fc0270d3648e406782ab011e114403484f50012195432d855d069a397c07f80d8811f002401386750d36191406080bf0fda48e4155801b00620814034817b195237546de8dcd11b236e46e0806109520ad41a683471a9a37140ef8a1907164554241841f00e2372446483e902990026013869b0cee002421e8645011e030491c81131951023e004844119a210f466680270cba19d433b8ca50bce176c04783e1147a47840768660811f00242208cd1194a001c0f7808f02e63272047c0270d3610f432280070aaa0d840d04009887a0022020c3911c9d0026013869b0c8a38f4220843700123a347218eb3007a01046ec815902be059436a8ea90e8a039c1178e228083009c721869b0cee08dc1de828b099e3812004c0090306009c22080410cea19dc047823719b60a0c0a3817700b2137a0bbc0a71b05023e00480270d36191433b808f045e044e15582ca811f01040bb8d4c801310dc2208041011e060c0138e3d0cea19dc089879f232a002403b8177050605fc05082f31ab5023e013869b011e1912089c0271c7a19dc0898237051600240ea819f004e38fc8a18e3a83ab009c0ea4009807a0022031c02700c6075671a84cf1be9018e0138e3d00c6067e2678dfd22863802089c07103aa067c08941d5804e38f47448e85094e)))) (q (q (ReplayFast.packedGroup 6 0x1c604380711b8e1a5c753800307b6085c4274071807a0a9417b82f1039201c42498155021d01c647e81a7048e13942c885e280730c54050403781622e5464590431b2e025c0598b4907662f3401b803900e20c141f78757016a308c1a08c49179615dc69f8499146502d682180971b2e2f345ca8c8b01662d241d98071006e00e400483050a0202ec842818d038e21d405a40bba086365c04b80b316922f3401c800900e22e542cf85e10ac6231a04bc071172a322c4c880bb184604bc0608009032e140405880970d46337a060d043018215b462440c1816201c405d83a1184502ee060800906ae02ec54d40c180e20c540508b95132204a490687510b2e1d2484190431916065c3fa84490d4641d462440bb851601c418a80a1172a2644094920d0e9e0424260802d17f2024443a829680e301c47ff904280e301c457b8a2b06e62e546cb8bcd18922c6c05d8b49226e0e3410c80c1132202cc6d080f10b02097a060c127001206d40cb8dfb1fc606fc7ed8d9d20b23eb40b78ee881772e541838c8b07660ccc0388b1b1892002451583731b2e2f34355870d18e61d6c582859d13221fac27a81c51f6501c657b8a2b06e62e5464588eb017626440608c4901922d241d986ab0e1a31cc3ab80710ec21e9c8b488ad031a308c000850908623bbc79d824316b503266cb8bcd071a3d5c03840c18ada410a05fc33306e60a2405140bb9916389c01ccda7011e1a5c01c40b5824e12f2059cbcd006e01a45e68a9b016600f42338b95190e21d405a838d15ee130411b8a2b032636ec16f90d107c102d633580690502385a059c699179a00e602c8039172902c61b98a2a806f023c01b859f21ca2c6a01bc05d0c324a1c17c803712be2f6475681ef1ffe040201cc039190e2a6c1388c8b01b6032406e85c3050a250c4af891903ce07a481786a3206100e66438a9b04e2322c47580390196033417e8ddf07c20a1456b8069074e0d241c684c1046e2bdc7f38fbd02ce12f201cca9b11d6063c27a85e30b72301c11080391691017e09d8b19105a10c41958f7900bd025e09787f4811f186403840878372016203ec231186d01e61b98f0b1e12180c6704045845a0c7a005d1f9241a088c0224007800e002a03bc007024901c6003881480c7001c7d24061800e1c1202ec00707f90166003871280af001c8234053800e0fea024c0070c810106003870a807b001c34e4035928a1a344bd403196060c145d1402d91e641c430b802d1ed61c6c2e28775058606441c7402d89da1064018861b188200d40c8871b13da15fc05280b3005a08ec6af83570fde34ec444402d806a00c430d8c41083202945af802d1a0e19a438040358062186c620819108321c6c4f6857f1182171430d8035071e250201ac2d102ba09f40b887ff0f9e210c11182cc80633dac38d88f3008200c48388617035e2ad406680dd006a0bbc73d8fd300b100d68d0823700aa02a409d89168063001c7d790710a160f9c018804100a623cc004833308321c6c28d84830c2e06bc8338f1300ae016409d838d03ee17144878e711cf6439c3848251050e032c071834f007a0aa401a8049081614bc36b80771dee3b9477c87b70dc63bf202cc0070b8a099434e405780d20d62029c053035e18e43c291d707c1014e003806900a601048388057072e09ec839405782762a2c73d405388320f4c1dd86630cd219b433886170a5101060c89070807b3f9c7f68fef1fe63bb47f58fcf1fd20ad41f492b8806b3fac77a8ffb035a3fe2013c6ef0dda00848c540158d522e5a004c015004e31840048aed0456286a013c37118ba3ffc635800915da31840138bed006a305c7208258801300f45478a1b004e002402082df05c62efc73b804787ca0f8427a838d215a178c0f7818e808300f45478b8918c2286c114802717da002463582950e6e39dc312809d198e305a01ec0a30012286c5c483730332318401e822310861f343aa847d167a1ab45df838d05d244da01eca1b06e6066401e87cd0eaa11f459e913500ad00f6630802717da00242ea8fd3182d009e6308bc103322e240138b3d001231ac01b8a8f0073010c051402780122f040138a8f006f13b40414027800e2f0463586170d3a01a45c48271061e2bb42a2838d1c2d00265e08015143631840048aed0456009c0348b89130604a4906874f0b0e25246354027804e00dc00a8c611cee260c60b812f167a0c0c01c8a8f045a0c7401dc74f0b0e210c0514039930604bc59e80090c320be414d91450e9e1d442c3859b057e2fb410e822518d500de00a8035a39a39da013c009002a2bb2004c0151cee005450d898318c2009c16f8035151e08a417082e500122fb410e8c6b0c3a29245c440098122286c11485cf11aa473460b8407025621ec24782c10faa19342cb8deb0386129c0f9800909b500d601382df002a0dac5df8a1b06e6318430c84f50c8a1874051803511ee106c63581db04f61f6c01b403589ea186401c8644804f00541b58bbf004e00d430c84f505f21fbc01ccb29015500de1c68b3c806b13ac47b841b0fde0be40ed8278804f005450d8c61151e31ac6918b88802b1aa40cc40098a620e1a003c0070d3619dc004804f046e0edc10989da8013001c22b80090306005400380270d3619dc6ec84fd03220ac2004c0070cea19dc192869b004e) (q (ReplayFast.packedGroup 6 0x2c59640cb801628e2064c00b14f903060058a968177002c53440b980162a9a05bc00b168502d60058bda8167002c60240b180162e8a052c00b18a9027e0058c80813b002c5ab4099801630c204bc00b16e102560058a588117002c588408980162dda042c00b160501be0058a4c80bf002c4a9405d80162782028c00b1339011e0058a868077002c5224033801627ca017c00b12f5009e00589448047002c50440158016005401180271331008e00580150c320be45cf802f001206d40cb802318fa229c4418a8b21ce02ac42b8056805f023c00a4027809a2d1a00ac00b173e2a8c00a8b01006e08b4013803b23f1009e00580f9002b002c00a8999146a0dcc5cf8aa3079a324c01b82290146253c3e687d70eaa16b423e8b53226a086489b838d0a8a06748d081411c7246ec002802d180202440378f6304e63b1a00acb4709ea002c2f385630bc607ec51a8aa3006e08a404e8c2d06e6009c600833f101e027c30b805104ae00540c5827b033a08f48d088e1192e071a013c00b18a200dc2038d8504da1eaa011c00b0d56324a010c5090011007e4078008802b088c275803d0bc6277402881c7064e09ea005c00b002a1abc35491cd18e9005600a8fff004d005600a801f055a05c43ff87a70132002c3548d051326309462583431eca219c57c401f802a1aa404c82ad00162cc434a87ff0f4e264c61288ad189500560058015005e008c0138099001600cc026801f004205d4789838d013a1aa4023843f23da13d45fd88531955007e0198027009a00bc004802302e21ffc3dd87a7003e219468585630b3e1b9435481710ffe1d2c04c800b153a309485c8da115f100ce0058d04805f009c011800b1a0a1a5c02c805d013223f42e18175071a13d42f185b915ad008e0138099020e377c02681c507fe0e4c0118009101e00845ae823d015a0732011c6a9004e002c0838b4b09ea3ffc0e285e31896008c61240278016410a00fcf1b0017046c02f8619001619a43ba801e80171004019801f02e21ffc3e78085004e002c01782230bf6100c4228d62810b3f4c0699140806705c43ff874b0f9e007c04a812700660f14201895b010a17d2019c027011200cc00f800b011600bc04a8027026614644228ac0812b022400f802702e21ffc3e783bb0806256c580822b0d6227c2045c223011305c43ff87cf0bf6100c00f884512922f14013c1710ffe1f3c005802700410216327829c80e720040044027803e088c4218118803f10040428bb302e21ffc3e7801f0446021403986b1001635da00fc05f00160214044830b065e1db46af802f0e5218644a0836d09ea009c045864900060cd445390cd003d022e75385e2804f009c47f81ce8113017c005802f010a186402e839704f6064481a906905610216005802102e21ffc3e78223129236c4111805f05f2021476f9136810b05c43ff87cf049e04b45b2403384563942005c05f010a00cc20081710ffe1d843a5800b0d521ac402b806716d102160168033062a10040b887ff1006017c044841b01160e5c042835d20d209ec02c4085862a1d2c042408b883613b401681430c36015c17c86450662076c1204089805a00cc18a840102e21ffc3a5880300be358c198808583fe2d94906822b13bd00ce20081710ffe1f843e7805f012a0c2c016803308260214044826b226e359a044c4131a2502162f6894904460cbc30a826a80670254200805f02e21ffc3e780891292088c3f085ed12b6100c30a802d186e021430d8ed3014a00cc0c891350116230453080b0811722346af408980be02541b68095168e13ac02f802d08020214044808b014a186c04b908d0935025e00481710ffe1e9c02f8403012e0ab464f8db0816300b48338929142e1fec2c0408b812a017c0168401010a022403e861b1da6022c0c28b468117088c0b887ff0f9e02e2044c24b071a359a042c05f0c36021404580890e6a098c4a04097867605040db4095880205c43ff87e10f9e200c02f861b1602093c2f6895b0446100c30a80951aba0be444482d50fa209bc30e87df0c8a116c27180410442000a04ac2a300bf1aa404a8aa5012a017c07e81710ffe1f3c04b91350446210c647409780be03f403481710ffe157c3e780eb10862bf204ac05f01fa05c43ff87cf1292088c89a820c80bf0254281840100d2025c3e780f30abe13d405886b100bd02c602c80b112b6359a058c48301e6173c2019039111a064422d8337073a12a41f484d30f3e4554213894f1ca1029e35d8a54812f1ffc0b8840080bf357408381710ffe1f3c02f8bb3012e38646b3409793ca297434f8ba680bf1dcc02f4095821a05c43ff87cf0d621aa40a7405f8afe017a03dc9591001019e033869905f20ac40c880670d320be4155923905160f3413c83e504ea019415b91a303820f848c4919f03e20dd2033c06700e30c5c34b83e103220762033cb3b079a01c40d9800300ce0a840e481cd064e07aa033c45b073a019c34b828b04f20ae486d807b12323a9c25280b706ed01ee34b802d014e23946aa8491039901c634b869905160f340ec83db230608cc0e080a7053e09e403d9125233e462419e838f17b20ddc2588334809b01c40c88493039a075c026857f08a641a482c81450bc60f841f280cb071a0252038c07100ba0f941f0825103a209e48cf833d1b8d) (ReplayFast.packedGroup 6 0x15c05c80cb003e225c3d585870065007e02b801f0166005401b80411f1100ce4a78036804b00940278bb301ce00cc528404f9766013c0128d59004a0b2c03e837b0205013e5d9802501be3444019c305041601f44c28102804b00cc5d98015006e009407f807d1b32040a012cd5f00fa040c27f88f7010e04e46c98025016a039c2d581970b161ef409587a91091009601281391a22065c0fa8d78806700cc082835f0d5a0b8c01b811b1a2222f400a4033806e00cc05d804f0452039c00a805b011a357c30b84ef0946127c201845b01ae227202dc0bb006608a40738271052e1cdc312811280ab09c4101404f86be013c05980b50172026405882e3006e046c4598014809f041403e81030d5a03fc5d98015006e2eb4041882a8013013c004405380020f12004c1411d2e0022027c1150976280c0a4402fa39a15ec01787d9014600b409b80370a0e074c6a385c11b1e253c04887d50b2e16640278db308b6005423181411e7a3e62027c57b0a0e100c1e2402f8142028c0178137006e0b2c03e804d009e007600e86ab03a6087c05b404f9a7e000c2018ba4809b00dc86e80d300760214024c1a30029011618f831d06e60c0c75140358c3e03d2017c68f00ea141c017830b06a23f1c09e8135006a44d403e4041823602e201ac06900c24174018c04f04f500be0178031026601d401a8d3f0af2249c69385e7027612640a381c8806b00bc03a81271a8e00dc0348d8d011e0052018c02f00b6339a017c02f0a0e0eec2018037103201a401a8d8d0d5608b40188b98806b00dc0348b0709863422017c81900ea351a013c0fb0d56047a00ec09d043e032a00dc13b2089001e84a800703850046116883d0089001e04a8091012d000e003800313f1001e82f80038022473400182090132049c89b80cf00460dcc5c38007074e022400d80ef0276065c8f487630c5a04bc051401b8112026438687570ec245d402b80fc800f0f840088127239a000c1049137000e037406780f100ae016446785bd05fa02bc08784d1029a03ba008c003239a0044104401998720472008c12700ae000c09586c3226e009c02880d9006e00540d180a2800f001c00191cd024e082489b8015006e17b427a8025027220d47ff805f00a2009c0798035005e3ecc2d987b30fd5001e00191cd024e015c1049137070a01544ba80a9215a0f82001c127038e01340e6800300220f840248041009a049c0e681c7000600441f283e10092016400381e911fa0f342e785e709b20064029801b003a2d7404d8e970e42444c01b8147027e038415981271dba056c2209181095a028c26d87a10e8a0bac176822900f20aa2029c019024e000c00883e1039a01340e3804900b202b48569137046e049c0e6804d038e000c00883e507c2012402c80ad019a001c1b281e9031a051c856813b226e0cb41a58345006e0b2c01f82a90146014c545807982f201e200cc003024e071c00881cd009a0f84024805903d2006405f80ad019a15f43be404983d21a6484d91f113ba00648d09187218a1c443224011838e07a402688fd039a0bf44e884c50022426c00c80ad07122232008c63f0079000e09381c7009a07342f190c5002200640aa80491512000a0aac5e3024e07340268d0b009645fc0088b930081054e01b822b01be0b2a0a8d03b1e2e061c7fe414f9cda027c2d080a4820300dc8e68100829b054c7a2414b8b0610fa0a3c583213105162c181b08013108c004414187ae002209fc5b9001104ee2db800882731a5c004404f8cbe013a02dc05b027d04c61b9847c825f0dcc393412986e6338a027c04f0261038e11191350595037e02b8d5881bb026406783b30111035e40d8cd2817b025c7038e0f0bd60c62055cfc11e0e05bc7f5408f845a37dc022408384520d7a03ecfff1abd01ee2be8df3111a13d481c86170ada419c4948f111c42285a03bc48308b6118c0048ed700f5019e0718d7301660b1c04b4057802a00dc17c861900ce13b4322861d00ae21bc06b82d480af00dc17c80670c3213b432283310f561d3c041802d00ee03743c284cd00ae1e0c00483e51a160d9403e8393062208240a18349062606548448d9a80fb0e3406f40578006015a03bc03700ce13b417c86190c8a475c30e8da51112016411180bd0005019e17c861901561fbc27c8b3b011e019c792807706ae01f4869928680ef0be430c80ab0fde13e40338f25114e139c22a80091d4a01dc66587430b8e00f203bc61900ed019e30c8066811f02ac3f784e709f20e4c41c8221011d02ae17c86191516019c05540d784de035a047c619011e01da033c06700790496355809c817f06a40044015802a359a005c00b017d00de0058036823f002c5634035801600d2018c00b0061046e00582fa8233002c12d408180160202089c00b04d1043e0058b14821b002c4be40c580160312085c00b0355035600580d48003002c00041098016047a015c00b0055030e00580c2807f002c01f40a38016028a083c00b12cd041600590068207002c2874101801646da07fc00b1b2103f600588f881f7002c82840f980162b7a07bc00b15fd03d600590b281e7002c27840f1801622ea077c00b181d03b60058b3481d7002c5bf40e980163112073c00b16cd03960058bde81c7002c59240db80162f9a06cc00b1239034e0058ab0819f))) (q (ReplayFast.packedGroup 5 0x8dc165800306ca354c0498fdf1ffe13d42f18d9d015637fc080400f800a050c00880250006001402b82cb046e004c00b80c30102003c08340179f36012c766818703010046002800b06ca00940018057059608dc00985630afa042401b844b01463e5c2f580110201004e00186170286346c01e400b800a009402b823700160014012837302a611b2007c03706e60094001831f0e9e161c006cd8b0145002e00290dd004a015c1658057215e0f9401c82df00ba044400a4005801a003c00281d30026058c1b98025226a004c8058581004e3f2a002c00f03a600340078025002e2f3c1b9800b0009005e00981630026009489b812700ae005c5b780c10a2e03a427f8037003e148a00bcd9b0026009489b812700ae1aac05c80cb014a20dc00f80368027009402b80130052005c06882390ed9004e0128057002601b489a400b8016042a009c02b042a042c169800b80160492007cfff001a00dc0128057001e004c19983ff161619ac18080590036101c00a8333021a17b400c85691d61006e01580db1ae602cc707801b012d004e015800d001e00dc012800300ae004c0378ea301da212400fc7ab0b0e044a009c00d004a44d4185801300620162009c02500ae44d47898219196e44dc8438015001a456c0028065040a13d42f183df074e038c0078037083e004c02380eb01b609c420390268027005401b8025000613fc28e84ff006e00542f6802509ea173c0068057083e3a5c0598e0f0232025c81390290d0a40ac2048405094e134c3cf801306121bea007c02509ea015c0118373001e033c89a82191e2632dc2f180fd2056385c02c80e5083e3a5c81384852051003e0058022801b00941c6800d001e008a00dc0371e6a1d5c3e78112801f00dc067802500ae032404c80890146253c0be8130801b007c007800d013e00941c680e9016e015c06083651a12069400a4019814a06f402380eb04520062006c037004a000c1c68057014600340378ea301da230c4a7400d80ae0e3400680a3006e006c0de8049008d006e01b838d06ca015c27f8015009e0c1c23f8f34801b00dc05185eb0172032c04e80a5048a15a436981290166003402c400f804a0e3402b8033013a02c404f830709ea00dc020801b014617ac4218501001e435a019c02500ae0e341b280150066000c27a8037003617b428080a30c3e350c7738067080601ea019c0c11a1202dc02180a2803f007c093812b0d5600ca027c08b012a068c02e403380a20054012805701620e3404e80b904e201fc027833f006e0104019404f870a01c413b40338166331c02a87cd011a46441c181ca803f028c01286ab0ae6) (q (ReplayFast.packedGroup 4 0xb401b800b226a44dc1c691410446015c78980a30bd60f7c8dd8121037600240a58015024e00ac002802d0bee1f5400085971cba054400380771c35002e02b8015000a00bc348800f002200b40098de319ae05840518037001643e4201800d002e032c07d809d01ea07e2009c013065e00140178691001e0044016918f006e028c2f5800b0806105400a8009001a005c05980510082289a00bc61f018e013a006d0af0172045c037400b800a4734002802f0d22003c0088d8f001a002c0108052802700140178691001e00440b080d1014600ac0168671061a3de47eb800d0026005c8c783231e8608547af80f9048a031200bc005005a003c017869100220c340688f790ce23f5c006885d0027363c0028de3210e002c0394011800a00b47e9820f12120c84053400f800a015c4d3400d800a00b4008400b800a00bc0b0814f0a1a05147a48f55032e0352004c021001100160078b6f000a04b40054005800a003c6c6400b800a003c6c6800b06ca009402b8d4703a6089c18f874f0b0e003401b40119a8e363c04885c0801f00140128057046e0b2c001800f00b2346c1928256801f003c012800500ae002c11b82cb00060d940088d1b039a071c01e804b031a00fc31e863f0bc60f84035812300c5004601b800f004a005400280570016) (ReplayFast.packedGroup 2 0xa168c003800100ae0b2c05180370bd617dc3eb85b5009a0114001801c800f015c00082cb006e00540348057014617ac00085f70f9a14e4003800913b200d446b40098fae16d43e68539000a0054010823f024e0c7c042803b01ee14b2003c005005a02f2000c005005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42992 : (runProg 6 (evenMask 217) (s42992,get4 s42992 0) p42992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7490,(R u1 Z4 1)⟩,⟨(R u12 Z777 12),(R Z5148 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1704 65),(R (R Z5748 u117 117) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,Z6430,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4368 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),Z5277,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1923 u117 117),(R (R Z5852 u124 124) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),Z6602,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4718 u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5414 u117 117) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,Z6794,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z561 12),(R Z5032 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1409,(R (R Z5558 u93 93) u127 127),Z1409,Z1409⟩,⟨(R (R Z2291 u76 76) u124 124),Z6252,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3644,Z7059,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4092,Z7593,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z5174 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R Z5775 u114 114) u117 117),Z1765,Z1765⟩,⟨Z2837,Z6476,Z2837,Z2837⟩⟩,⟨⟨Z289,(R Z4463 u124 124),Z289,Z289⟩,⟨Z1114,(R (R Z5305 u115 115) u124 124),Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z5966,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z3220 64),Z6642,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4921,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R Z5459 u115 115),Z1316,Z1316⟩,⟨(R (R Z2157 u46 46) u58 58),Z6122,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3503,Z6885,Z3503,Z3503⟩⟩,⟨⟨Z621,(R Z5060 u84 84),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z6312 u80 80),Z2402,Z2402⟩,⟨Z3694,Z7097,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4168 u84 84) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5200,Z917,Z917⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5797 u115 115),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u120 Z2920 120),Z6516,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4595,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5345,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5998,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,Z6708,Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),Z4958,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1364,(R Z5490 u117 117),Z1364,Z1364⟩,⟨Z2207,Z6158,Z2207,Z2207⟩,⟨Z3547,Z6904,Z3547,Z3547⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5081 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1585,(R Z5631 u127 127),Z1585,Z1585⟩,⟨Z2438,Z6362,Z2438,Z2438⟩,⟨Z3739,Z7207,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4261,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z5240,Z976,Z976⟩,⟨Z1877,(R (R Z5826 u114 114) u124 124),Z1877,Z1877⟩,⟨(R u121 Z2955 121),Z6556,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4670 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1183,(R Z5384 u114 114),Z1183,Z1183⟩,⟨Z2058,Z6036,Z2058,Z2058⟩,⟨Z3380,Z6759,Z3380,Z3380⟩⟩,⟨⟨(R Z543 u76 76),(R Z4989 u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1392,(R (R Z5515 u93 93) u114 114),Z1392,Z1392⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨Z3591,Z6961,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5716 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6398,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3803,Z7337,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,Z7512,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5155 u84 84) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,(R Z5755 u114 114),Z1732,Z1732⟩,⟨(R Z2637 u52 52),Z6438,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4402 u93 93) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5284 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,(R (R (R Z5859 u114 114) u117 117) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z6610,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u124 124) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z5423 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3456,Z6799,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z565 12),(R Z5040 u124 124),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1413 12),(R (R Z5564 u93 93) u124 124),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6268,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3651,(R Z7072 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u117 117),Z7646,(R u65 Z29 65)⟩,⟨Z877,(R (R (R Z5179 u84 84) u114 114) u117 117),Z877,Z877⟩,⟨(R Z1789 u36 36),(R (R Z5781 u115 115) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2843,Z6490,Z2843,Z2843⟩⟩,⟨⟨Z294,(R Z4467 u127 127),Z294,Z294⟩,⟨(R Z1123 u94 94),Z5314,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z5974,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6658,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4928,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1336 u94 94),Z5464,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2164,Z6130,Z2164,Z2164⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨Z632,(R Z5065 u84 84),Z632,Z632⟩,⟨Z1554,(R Z5606 u124 124),Z1554,Z1554⟩,⟨Z2412,(R Z6328 u80 80),Z2412,Z2412⟩,⟨Z3710,Z7133,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4184 u84 84) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z5215,Z940,Z940⟩,⟨(R u100 Z1857 100),(R (R Z5805 u114 114) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2940 57),Z6524,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4624,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5351 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6006,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z6731,Z3328,Z3328⟩⟩,⟨⟨(R Z492 u76 76),(R Z4966 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1373,(R (R Z5497 u114 114) u124 124),Z1373,Z1373⟩,⟨Z2220,(R Z6174 u80 80),Z2220,Z2220⟩,⟨Z3563,Z6914,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5089 u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1604 u127 127),(R Z5637 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6370,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3756,Z7248,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,(R Z5245 u124 124),Z984,Z984⟩,⟨Z1893,(R (R Z5831 u115 115) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6568,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4687 u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R Z5391 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2064 120),Z6046,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3386,Z6769,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z548 12),(R Z5007 u115 115),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1397 12),(R (R Z5520 u93 93) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2246 12),Z6214,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3596,Z6993,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z5118 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5724 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3823,(R Z7400 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,Z7568,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5163 u84 84) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u36 36),(R Z5760 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6450,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4408 u93 93) u117 117),Z267,Z267⟩,⟨Z1082,(R Z5291 u127 127),Z1082,Z1082⟩,⟨Z1951,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1951,Z1951⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6620,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4905 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),(R (R Z5429 u93 93) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3472,Z6829,Z3472,Z3472⟩⟩,⟨⟨Z603,(R (R Z5045 u114 114) u124 124),Z603,Z603⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5571 u93 93) u127 127),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2334,Z6284,Z2334,Z2334⟩,⟨Z3666,Z7082,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4121 u84 84),Z7675,(R u65 Z33 65)⟩,⟨Z895,(R (R (R Z5185 u84 84) u115 115) u124 124),Z895,Z895⟩,⟨(R Z1817 u115 115),(R (R Z5788 u124 124) u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6498,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z298,(R Z4547 u124 124),Z298,Z298⟩,⟨(R Z1128 u94 94),(R Z5325 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6672,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z472,(R Z4936 u127 127),Z472,Z472⟩,⟨(R Z1340 u94 94),(R Z5475 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2187 u110 110),Z6138,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5071 u84 84) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1565,(R Z5615 u124 124),Z1565,Z1565⟩,⟨Z2425,(R Z6340 u80 80),Z2425,Z2425⟩,⟨Z3716,(R Z7191 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4200 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5222 u93 93),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5812 u117 117) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z2947 57),Z6536,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4633 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5375,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z3352,Z6737,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4975 u93 93) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1379,(R (R Z5502 u115 115) u127 127),Z1379,Z1379⟩,⟨Z2226,Z6182,Z2226,Z2226⟩,⟨Z3569,Z6923,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5096 u84 84) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R (R Z5643 u115 115) u117 117),Z1614,Z1614⟩,⟨Z2459,Z6378,Z2459,Z2459⟩,⟨Z3778,(R Z7295 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u93 93),Z141,Z141⟩,⟨Z1032,(R Z5267 u127 127),Z1032,Z1032⟩,⟨Z1898,(R (R Z5839 u114 114) u117 117),Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z6576,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4702 u115 115) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5397 u114 114),Z1210,Z1210⟩,⟨Z2071,Z6056,Z2071,Z2071⟩,⟨Z3427,(R Z6782 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z552 12),(R Z5015 u114 114),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1401,(R (R Z5540 u93 93) u124 124),Z1401,Z1401⟩,⟨Z2254,Z6222,Z2254,Z2254⟩,⟨Z3611,Z7024,Z3611,Z3611⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5123 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5732 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6414,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3835,(R Z7407 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,Z7589,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5168 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1749 100),(R Z5767 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6460,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z271,(R (R Z4418 u93 93) u127 127),Z271,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5297 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u126 Z3197 126),Z6634,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4914 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5438 u115 115),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2131,Z6114,Z2131,Z2131⟩,⟨Z3488,Z6844,Z3488,Z3488⟩⟩,⟨⟨Z612,(R (R Z5052 u117 117) u124 124),Z612,Z612⟩,⟨Z1459,(R (R (R Z5577 u93 93) u115 115) u117 117),Z1459,Z1459⟩,⟨(R Z2345 u110 110),(R Z6300 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3677,Z7088,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4132 u84 84),Z7754,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5192 u84 84) u124 124) u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1848 100),(R Z5792 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6508,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4583 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5990,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,Z6688,Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z4948 u117 117),Z484,Z484⟩,⟨Z1352,(R Z5483 u115 115),Z1352,Z1352⟩,⟨Z2196,Z6150,Z2196,Z2196⟩,⟨Z3531,Z6897,Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z5077 u84 84),Z654,Z654⟩,⟨Z1577,Z5625,Z1577,Z1577⟩,⟨Z2429,Z6354,Z2429,Z2429⟩,⟨Z3733,(R Z7199 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4247 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5233 u93 93) u124 124),Z971,Z971⟩,⟨(R u100 Z1866 100),(R Z5818 u115 115),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2951 121),Z6548,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4646 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5380 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),Z6026,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3372,(R Z6749 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z535,Z4982,Z535,Z535⟩,⟨Z1388,(R Z5510 u93 93),Z1388,Z1388⟩,⟨Z2237,Z6192,Z2237,Z2237⟩,⟨Z3575,(R Z6937 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5107 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1626 64),(R (R Z5649 u117 117) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2471 64),Z6386,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3784,Z7309,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4354 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R Z5271 u114 114),Z1046,Z1046⟩,⟨Z1919,(R (R Z5845 u115 115) u124 124),Z1919,Z1919⟩,⟨Z3018,Z6586,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4707 u115 115) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),(R (R Z5407 u114 114) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6064,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3441,(R Z6788 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z557 12),(R Z5020 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1405,(R (R Z5550 u93 93) u127 127),Z1405,Z1405⟩,⟨Z2269,(R Z6236 u80 80),Z2269,Z2269⟩,⟨Z3633,Z7043,Z3633,Z3633⟩⟩,⟨⟨Z773,(R Z5141 u84 84),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6422,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3841,(R Z7415 u80 80),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7491,(R u1 Z5 1)⟩,⟨Z782,(R Z5150 u84 84),Z782,Z782⟩,⟨Z1712,(R (R Z5749 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2632,Z6432,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),Z5278,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z6604,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4719 u117 117) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R (R Z5417 u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z6078,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3451,Z6795,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z562 12),(R Z5034 u124 124),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u12 Z1410 12),(R Z5559 u93 93),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨Z3645,(R Z7068 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4100 u114 114),Z7594,(R u65 Z26 65)⟩,⟨Z864,(R (R Z5176 u84 84) u124 124),Z864,Z864⟩,⟨Z1779,(R (R Z5777 u114 114) u124 124),Z1779,Z1779⟩,⟨Z2839,Z6478,Z2839,Z2839⟩⟩,⟨⟨Z291,(R Z4464 u124 124),Z291,Z291⟩,⟨Z1115,(R (R Z5308 u117 117) u124 124),Z1115,Z1115⟩,⟨(R Z1976 u110 110),Z5968,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u64 Z3221 64),Z6644,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4923 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R Z5460 u117 117),Z1317,Z1317⟩,⟨(R (R Z2159 u46 46) u58 58),Z6124,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3505,(R Z6886 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z623,(R Z5062 u84 84),Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,(R Z6316 u80 80),Z2403,Z2403⟩,⟨Z3696,Z7101,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4171 u84 84) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,Z5201,Z922,Z922⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5798 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6518,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5346 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6000,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨(R Z489 u76 76),(R Z4962 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1365,(R Z5492 u124 124),Z1365,Z1365⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3548,Z6907,Z3548,Z3548⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5086 u84 84) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5632 u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2440,Z6364,Z2440,Z2440⟩,⟨Z3741,Z7215,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,(R Z5241 u114 114),Z978,Z978⟩,⟨Z1879,(R (R Z5827 u114 114) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6558,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4672 u127 127),Z334,Z334⟩,⟨Z1193,(R Z5388 u124 124),Z1193,Z1193⟩,⟨(R u120 Z2059 120),Z6038,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3382,Z6760,Z3382,Z3382⟩⟩,⟨⟨(R Z544 u76 76),(R Z4990 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1393,(R (R Z5516 u93 93) u115 115),Z1393,Z1393⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨Z3593,Z6972,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5718,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6400,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3805,Z7359,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7517,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z5156 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R Z5756 u115 115),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2731,Z6440,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4404 u93 93) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5287 u115 115),Z1076,Z1076⟩,⟨Z1937,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3033 57),Z6612,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4731 u124 124) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5425 u93 93) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3458,Z6805,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z570 12),(R Z5041 u127 127),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1414 12),(R (R Z5565 u93 93) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6272,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3661,(R Z7073 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u124 124),Z7647,(R u65 Z30 65)⟩,⟨Z879,(R (R (R Z5181 u84 84) u114 114) u124 124),Z879,Z879⟩,⟨(R Z1790 u36 36),(R (R Z5782 u115 115) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2848 u56 56),Z6492,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z295,(R Z4532 u114 114),Z295,Z295⟩,⟨(R Z1124 u94 94),Z5316,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z5976,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6660,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4929,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1337 u94 94),(R Z5469 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2177,Z6132,Z2177,Z2177⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨(R Z646 u93 93),(R Z5066 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1557,(R Z5607 u127 127),Z1557,Z1557⟩,⟨Z2413,(R Z6332 u80 80),Z2413,Z2413⟩,⟨Z3712,Z7174,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4186 u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R Z5218 u117 117),Z942,Z942⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5806 u114 114) u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4628 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5371 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R Z6733 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z4968 u93 93),Z493,Z493⟩,⟨Z1374,(R (R Z5498 u114 114) u127 127),Z1374,Z1374⟩,⟨Z2222,(R Z6176 u80 80),Z2222,Z2222⟩,⟨Z3564,Z6918,Z3564,Z3564⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5091 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5639 u114 114) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6372,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3763,Z7253,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,(R Z5246 u127 127),Z987,Z987⟩,⟨Z1894,(R (R Z5833 u117 117) u124 124),Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6570,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4688 u114 114) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R Z5392 u115 115),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u100 Z2067 100),Z6048,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3388,Z6770,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z549 12),(R Z5008 u117 117),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1398,(R Z5534 u93 93),Z1398,Z1398⟩,⟨Z2248,Z6216,Z2248,Z2248⟩,⟨Z3608,Z6995,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z748 71),(R Z5119 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5728 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6408,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3824,(R Z7403 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u84 84),Z7572,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5164 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1739 100),(R Z5762 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6452,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4414 u93 93) u124 124),Z268,Z268⟩,⟨Z1088,(R Z5292 u114 114),Z1088,Z1088⟩,⟨Z1954,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1954,Z1954⟩,⟨(R u64 Z3090 64),Z6626,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4906 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6108,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3473,Z6830,Z3473,Z3473⟩⟩,⟨⟨Z605,(R (R Z5046 u114 114) u127 127),Z605,Z605⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2336,Z6292,Z2336,Z2336⟩,⟨Z3670,Z7084,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u84 84),Z7742,(R u65 Z34 65)⟩,⟨Z907,(R (R (R Z5186 u84 84) u115 115) u127 127),Z907,Z907⟩,⟨(R u100 Z1845 100),Z5789,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6500,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4550 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,(R Z5326 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5984,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6674,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z473,Z4939,Z473,Z473⟩,⟨Z1341,(R Z5477 u117 117),Z1341,Z1341⟩,⟨(R Z2188 u110 110),Z6142,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3527,Z6894,Z3527,Z3527⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5072 u84 84) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1566,(R Z5616 u127 127),Z1566,Z1566⟩,⟨Z2426,(R Z6348 u80 80),Z2426,Z2426⟩,⟨Z3718,(R Z7192 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4201,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5227 u93 93),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u100 Z1862 100),(R (R Z5813 u117 117) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6538,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4636 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5376 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2051 u36 36) u56 56),Z6016,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z3353,Z6738,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4977 u93 93) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1381,(R (R Z5504 u117 117) u124 124),Z1381,Z1381⟩,⟨Z2230,Z6184,Z2230,Z2230⟩,⟨Z3570,Z6926,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5100 u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1615 64),(R (R Z5645 u115 115) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2461,Z6380,Z2461,Z2461⟩,⟨Z3780,(R Z7296 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4319,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1038,Z5268,Z1038,Z1038⟩,⟨Z1899,(R (R Z5841 u114 114) u124 124),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4703 u115 115) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R Z5401 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2072 120),Z6058,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3428,(R Z6783 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z553 12),(R Z5016 u115 115),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1402 12),(R (R Z5541 u93 93) u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2255 12),Z6224,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3613,(R Z7038 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5125 u84 84) u124 124),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1692 65),(R Z5734 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,Z6416,Z2570,Z2570⟩,⟨Z3837,(R Z7408 u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u93 93),Z7590,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z5170 u84 84) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1751 100),(R Z5768 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2818 126),Z6464,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z284,(R (R Z4420 u93 93) u127 127),Z284,Z284⟩,⟨Z1103,(R (R Z5301 u114 114) u124 124),Z1103,Z1103⟩,⟨(R Z1971 u110 110),Z5960,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),Z6636,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4917 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5439 u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2136,Z6116,Z2136,Z2136⟩,⟨Z3498,Z6855,Z3498,Z3498⟩⟩,⟨⟨Z615,(R (R Z5053 u117 117) u127 127),Z615,Z615⟩,⟨Z1461,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1461,Z1461⟩,⟨(R Z2346 u110 110),(R Z6304 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3689,Z7091,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4148 u84 84),Z7755,(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u114 114),Z5195,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z1849 100),(R Z5794 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u120 Z2914 120),Z6510,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4584 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1139 7),Z5341,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5992,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3320,Z6690,Z3320,Z3320⟩⟩,⟨⟨Z485,(R Z4950 u124 124),Z485,Z485⟩,⟨Z1358,(R Z5484 u117 117),Z1358,Z1358⟩,⟨Z2198,Z6152,Z2198,Z2198⟩,⟨Z3534,Z6898,Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z5078 u84 84),Z657,Z657⟩,⟨Z1578,(R Z5627 u115 115),Z1578,Z1578⟩,⟨Z2431,Z6356,Z2431,Z2431⟩,⟨Z3735,Z7202,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4248 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,(R (R Z5234 u93 93) u127 127),Z972,Z972⟩,⟨Z1871,(R Z5819 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6550,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4648 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5381 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6028,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3373,Z6750,Z3373,Z3373⟩⟩,⟨⟨Z538,Z4983,Z538,Z538⟩,⟨Z1389,(R Z5512 u93 93),Z1389,Z1389⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3578,Z6946,Z3578,Z3578⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5108 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R (R Z5652 u124 124) u127 127),Z1637,Z1637⟩,⟨Z2472,Z6388,Z2472,Z2472⟩,⟨Z3786,Z7311,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z194,(R Z4356 u117 117),Z194,Z194⟩,⟨Z1047,(R Z5272 u115 115),Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R (R Z5846 u115 115) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3019 57),Z6588,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4715 u117 117) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R (R Z5410 u115 115) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2076 120),Z6068,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3443,(R Z6789 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z558 12),(R Z5027 u124 124),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u12 Z1406 12),(R Z5551 u93 93),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u100 Z2270 100),Z6240,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3635,Z7048,Z3635,Z3635⟩⟩,⟨⟨Z774,(R (R Z5144 u84 84) u117 117),Z774,Z774⟩,⟨(R u65 Z1700 65),(R (R Z5742 u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6424,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3854,(R Z7436 u80 80),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z7497,(R u1 Z6 1)⟩,⟨Z811,(R (R Z5152 u84 84) u115 115),Z811,Z811⟩,⟨Z1720,(R (R Z5752 u124 124) u127 127),Z1720,Z1720⟩,⟨(R Z2634 u52 52),Z6434,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4390 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5279 u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1925,(R (R (R Z5856 u114 114) u115 115) u127 127),Z1925,Z1925⟩,⟨(R u57 Z3030 57),Z6606,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4720 u117 117) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),(R Z5418 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3452,Z6796,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z563 12),(R Z5035 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1411 12),(R (R Z5561 u93 93) u115 115),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3647,(R Z7070 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4104 u115 115),Z7596,(R u65 Z27 65)⟩,⟨Z868,(R (R Z5177 u84 84) u127 127),Z868,Z868⟩,⟨(R Z1787 u36 36),(R (R Z5778 u114 114) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2840,Z6480,Z2840,Z2840⟩⟩,⟨⟨Z292,(R Z4465 u127 127),Z292,Z292⟩,⟨Z1118,(R (R Z5309 u117 117) u127 127),Z1118,Z1118⟩,⟨Z1977,(R Z5970 u80 80),Z1977,Z1977⟩,⟨Z3231,Z6652,Z3231,Z3231⟩⟩,⟨⟨Z436,Z4924,Z436,Z436⟩,⟨Z1322,(R Z5462 u124 124),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z6126,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3506,Z6887,Z3506,Z3506⟩⟩,⟨⟨Z625,(R Z5063 u84 84),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5601,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,(R Z6320 u80 80),Z2404,Z2404⟩,⟨Z3707,Z7130,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4176 u84 84) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5206 u124 124),Z926,Z926⟩,⟨(R u100 Z1855 100),(R Z5800 u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6520,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4616 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5348 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6002,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,Z6715,Z3325,Z3325⟩⟩,⟨⟨(R Z490 u76 76),(R Z4964 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1368,(R Z5493 u127 127),Z1368,Z1368⟩,⟨Z2213,Z6168,Z2213,Z2213⟩,⟨Z3550,Z6908,Z3550,Z3550⟩⟩,⟨⟨Z683,(R (R Z5087 u84 84) u127 127),Z683,Z683⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5634 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2448 u127 127),Z6366,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3750,Z7217,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4284,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,(R Z5242 u115 115),Z981,Z981⟩,⟨Z1885,(R (R Z5828 u115 115) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6560,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4680 u114 114) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1194,(R Z5389 u127 127),Z1194,Z1194⟩,⟨(R u100 Z2061 100),Z6040,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3384,(R Z6764 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z545,Z5004,Z545,Z545⟩,⟨Z1394,(R (R Z5517 u93 93) u117 117),Z1394,Z1394⟩,⟨Z2243,Z6210,Z2243,Z2243⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R Z5116 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5721 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6402,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3806,(R Z7398 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z7523,(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5158 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1735 u36 36),(R Z5757 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2735,Z6446,Z2735,Z2735⟩⟩,⟨⟨Z247,(R (R Z4405 u93 93) u117 117),Z247,Z247⟩,⟨Z1077,(R Z5288 u117 117),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5864 u115 115) u117 117) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z6614,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4732 u124 124) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R Z5426 u93 93) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,Z6807,Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R Z5042 u114 114) u115 115),Z599,Z599⟩,⟨Z1421,(R (R Z5566 u93 93) u114 114),Z1421,Z1421⟩,⟨(R (R Z2320 u46 46) u61 61),Z6276,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3663,(R Z7077 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4118 u127 127),Z7648,(R u65 Z31 65)⟩,⟨Z882,(R (R (R Z5182 u84 84) u114 114) u127 127),Z882,Z882⟩,⟨Z1791,(R (R Z5784 u117 117) u124 124),Z1791,Z1791⟩,⟨(R Z2849 u56 56),Z6494,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z296,(R Z4540 u117 117),Z296,Z296⟩,⟨(R Z1126 u94 94),Z5318,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z5978,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6664,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z456 12),Z4930,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1338,(R Z5471 u124 124),Z1338,Z1338⟩,⟨(R Z2183 u110 110),Z6134,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3521,Z6891,Z3521,Z3521⟩⟩,⟨⟨Z647,(R (R Z5068 u84 84) u115 115),Z647,Z647⟩,⟨Z1560,Z5608,Z1560,Z1560⟩,⟨Z2417,(R Z6334 u80 80),Z2417,Z2417⟩,⟨Z3713,Z7178,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4187 u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5220 u124 124),Z943,Z943⟩,⟨(R u100 Z1859 100),(R (R Z5809 u115 115) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4630 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5372 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6010,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z6734,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z497 12),(R Z4971 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1375,(R (R Z5499 u115 115) u117 117),Z1375,Z1375⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨Z3566,Z6919,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5093 u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1606,(R (R Z5641 u114 114) u124 124),Z1606,Z1606⟩,⟨(R Z2453 u127 127),Z6374,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3775,Z7287,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u52 52),Z5260,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1895,(R (R Z5834 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4690 u114 114) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u56 56),(R Z5395 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6052,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3390,(R Z6779 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z550 12),(R Z5010 u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1399,(R (R Z5537 u93 93) u115 115),Z1399,Z1399⟩,⟨(R u12 Z2249 12),Z6218,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3609,Z6996,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z5120 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5730 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6410,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3830,(R Z7404 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,Z7578,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5165 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1740 100),(R Z5764 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6454,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4415 u93 93) u124 124),Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5293 u115 115),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R (R Z3095 u52 52) u58 58),Z6628,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4907 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5435,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6110 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3475,Z6838,Z3475,Z3475⟩⟩,⟨⟨Z606,(R (R Z5047 u115 115) u117 117),Z606,Z606⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5575 u93 93) u114 114) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R Z2342 u110 110),(R Z6294 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3671,Z7085,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z7743,Z35⟩,⟨(R Z911 u84 84),(R (R (R Z5188 u84 84) u117 117) u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1846 100),(R Z5790 u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u120 Z2908 120),Z6502,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4552 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5336 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,Z6678,Z3317,Z3317⟩⟩,⟨⟨Z476,(R Z4946 u114 114),Z476,Z476⟩,⟨Z1347,(R Z5479 u124 124),Z1347,Z1347⟩,⟨Z2189,Z6144,Z2189,Z2189⟩,⟨Z3528,Z6895,Z3528,Z3528⟩⟩,⟨⟨Z652,(R Z5073 u84 84),Z652,Z652⟩,⟨Z1568,Z5618,Z1568,Z1568⟩,⟨Z2427,Z6350,Z2427,Z2427⟩,⟨Z3719,(R Z7197 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4221,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5228 u93 93),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5816 u124 124) u127 127),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2949 121),Z6542,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4641 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5377 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z6018,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3357,Z6743,Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4978 u93 93) u127 127),Z519,Z519⟩,⟨Z1384,(R (R Z5505 u117 117) u127 127),Z1384,Z1384⟩,⟨Z2233,Z6188,Z2233,Z2233⟩,⟨Z3572,Z6929,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5101 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1616 64),(R (R Z5646 u115 115) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u64 Z2462 64),Z6382,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3782,(R Z7298 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4328,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1041,Z5269,Z1041,Z1041⟩,⟨Z1908,(R (R Z5842 u114 114) u127 127),Z1908,Z1908⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6582,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4704 u115 115) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R Z5402 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6060,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3430,(R Z6785 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z554 12),(R Z5017 u117 117),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1403,(R (R Z5545 u93 93) u114 114),Z1403,Z1403⟩,⟨(R u12 Z2258 12),Z6232,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3620,Z7040,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5126 u84 84) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1694 65),(R Z5736 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6418,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3839,(R Z7412 u80 80),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,Z7591,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z5171 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1753 100),(R Z5772 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2825,Z6468,Z2825,Z2825⟩⟩,⟨⟨Z287,Z4440,Z287,Z287⟩,⟨Z1105,(R (R Z5302 u114 114) u127 127),Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z5962,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6638,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4919 u84 84) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5441 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2138,Z6118,Z2138,Z2138⟩,⟨Z3500,Z6878,Z3500,Z3500⟩⟩,⟨⟨Z618,(R (R Z5056 u124 124) u127 127),Z618,Z618⟩,⟨Z1464,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1464,Z1464⟩,⟨Z2347,(R Z6308 u80 80),Z2347,Z2347⟩,⟨Z3690,Z7094,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4160 u84 84),Z7763,(R u1 Z39 1)⟩,⟨(R Z915 u114 114),Z5198,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5795 u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6512,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4586 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5342,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5994,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,Z6698,Z3321,Z3321⟩⟩,⟨⟨Z486,(R Z4951 u127 127),Z486,Z486⟩,⟨Z1359,(R Z5486 u124 124),Z1359,Z1359⟩,⟨Z2200,Z6154,Z2200,Z2200⟩,⟨Z3545,Z6900,Z3545,Z3545⟩⟩,⟨⟨Z663,(R Z5079 u84 84),Z663,Z663⟩,⟨Z1579,(R Z5628 u117 117),Z1579,Z1579⟩,⟨Z2432,Z6358,Z2432,Z2432⟩,⟨Z3737,Z7203,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4250 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,Z5236,Z973,Z973⟩,⟨Z1873,(R Z5821 u124 124),Z1873,Z1873⟩,⟨(R u121 Z2953 121),Z6552,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4666 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,Z5382,Z1177,Z1177⟩,⟨(R (R Z2056 u36 36) u56 56),Z6030,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3375,Z6753,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R Z4985 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,(R Z5513 u93 93),Z1390,Z1390⟩,⟨Z2239,Z6196,Z2239,Z2239⟩,⟨Z3579,Z6947,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5110 u84 84) u93 93) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5711 u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2485,Z6390,Z2485,Z2485⟩,⟨Z3792,Z7322,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4363 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5275 u124 124),Z1049,Z1049⟩,⟨(R Z1921 u117 117),(R (R Z5848 u117 117) u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3020 57),Z6592,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4716 u117 117) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),(R (R Z5411 u115 115) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z3445,(R Z6790 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z559 12),(R Z5030 u114 114),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1407,(R Z5552 u93 93),Z1407,Z1407⟩,⟨(R u100 Z2273 100),Z6244,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3641,Z7049,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5146 u84 84) u124 124),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1701 65),(R (R Z5745 u115 115) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z6426,Z2625,Z2625⟩,⟨Z3858,(R Z7447 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z7501,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z5153 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5754,Z1729,Z1729⟩,⟨(R Z2635 u52 52),Z6436,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5283 u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1928,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1928,Z1928⟩,⟨(R u57 Z3031 57),Z6608,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4729 u124 124) u127 127),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5420 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),Z6084,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3454,Z6798,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z564 12),(R Z5036 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1412,(R (R Z5562 u93 93) u117 117),Z1412,Z1412⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨Z3649,(R Z7071 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4105 u117 117),Z7644,(R u65 Z28 65)⟩,⟨Z875,(R (R (R Z5178 u84 84) u114 114) u115 115),Z875,Z875⟩,⟨(R Z1788 u36 36),(R (R Z5779 u115 115) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2842,Z6484,Z2842,Z2842⟩⟩,⟨⟨Z293,(R Z4466 u127 127),Z293,Z293⟩,⟨Z1121,(R (R Z5312 u124 124) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z5972 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3237 u61 61),Z6656,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨Z1328,(R Z5463 u127 127),Z1328,Z1328⟩,⟨(R (R Z2162 u46 46) u58 58),Z6128,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3509,Z6888,Z3509,Z3509⟩⟩,⟨⟨Z629,(R Z5064 u84 84),Z629,Z629⟩,⟨Z1553,(R Z5604 u117 117),Z1553,Z1553⟩,⟨Z2407,(R Z6324 u80 80),Z2407,Z2407⟩,⟨Z3708,Z7132,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4183 u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R Z5207 u127 127),Z938,Z938⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5801 u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u57 Z2939 57),Z6522,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4618 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5350 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6004,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z6721,Z3326,Z3326⟩⟩,⟨⟨Z491,(R Z4965 u127 127),Z491,Z491⟩,⟨Z1372,(R (R Z5495 u114 114) u117 117),Z1372,Z1372⟩,⟨Z2219,Z6172,Z2219,Z2219⟩,⟨Z3551,Z6909,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5088 u84 84) u93 93),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5636 u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z6368,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3754,Z7232,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z5243 u117 117),Z982,Z982⟩,⟨Z1888,(R (R Z5830 u115 115) u124 124),Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6566,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4686 u114 114) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z5390,Z1203,Z1203⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z6044 u80 80),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3385,Z6765,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z547 12),Z5005,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1396,(R (R Z5519 u93 93) u124 124),Z1396,Z1396⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨Z3595,Z6992,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R Z5117 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5723 u124 124),Z1659,Z1659⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6404,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3809,(R Z7399 u80 80),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,Z7527,(R u1 Z16 1)⟩,⟨Z833,(R (R Z5161 u84 84) u117 117),Z833,Z833⟩,⟨(R Z1736 u36 36),(R Z5759 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2738,Z6448,Z2738,Z2738⟩⟩,⟨⟨Z259,(R (R Z4406 u93 93) u117 117),Z259,Z259⟩,⟨Z1079,(R Z5290 u124 124),Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5865 u115 115) u117 117) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z6618,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4904 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6104,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3471,Z6808,Z3471,Z3471⟩⟩,⟨⟨Z602,(R (R Z5043 u114 114) u117 117),Z602,Z602⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5570 u93 93) u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2332,Z6280,Z2332,Z2332⟩,⟨Z3665,(R Z7078 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u127 127),Z7654,(R u65 Z32 65)⟩,⟨Z885,(R (R (R Z5183 u84 84) u115 115) u117 117),Z885,Z885⟩,⟨(R u100 Z1793 100),(R (R Z5785 u117 117) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2850 u56 56),Z6496,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z297,(R Z4546 u124 124),Z297,Z297⟩,⟨(R Z1127 u94 94),(R Z5323 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z5980,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6670,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z459,(R Z4935 u124 124),Z459,Z459⟩,⟨(R Z1339 u94 94),(R Z5472 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2185 u110 110),Z6136,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5069 u84 84) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1564,Z5610,Z1564,Z1564⟩,⟨Z2418,(R Z6336 u80 80),Z2418,Z2418⟩,⟨Z3715,Z7179,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4190,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z5221 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5810 u115 115) u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z2946 57),Z6534,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4632 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5373,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z6012,Z2024,Z2024⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z499 12),(R Z4972 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1376,(R (R Z5501 u115 115) u124 124),Z1376,Z1376⟩,⟨Z2225,Z6180,Z2225,Z2225⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩,⟨⟨Z705,(R Z5095 u84 84),Z705,Z705⟩,⟨Z1611,(R (R Z5642 u114 114) u127 127),Z1611,Z1611⟩,⟨Z2454,Z6376,Z2454,Z2454⟩,⟨Z3776,(R Z7293 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4313 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5266 u124 124),Z1023,Z1023⟩,⟨Z1897,(R (R Z5837 u124 124) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6574,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4691 u114 114) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u56 56),(R Z5396 u127 127),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2070 120),Z6054,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3425,(R Z6780 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z551 12),(R Z5011 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1400 12),(R (R Z5538 u93 93) u117 117),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2252 12),Z6220,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3610,Z7017,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5121 u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),(R Z5731 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6412,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3833,(R Z7406 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,Z7588,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5167 u84 84) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5766 u124 124),Z1743,Z1743⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6456,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z270,(R (R Z4416 u93 93) u124 124),Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5296 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z5956,Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6632,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4910 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R Z5437 u114 114),Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z6112 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3477,Z6842,Z3477,Z3477⟩⟩,⟨⟨Z609,(R (R Z5049 u115 115) u124 124),Z609,Z609⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z5576 u93 93) u114 114) u127 127),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R Z2344 u110 110),(R Z6296 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3674,Z7087,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),Z7747,(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5791 u115 115),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6506,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4582 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5338 u93 93) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z6680,Z3318,Z3318⟩⟩,⟨⟨Z483,(R Z4947 u115 115),Z483,Z483⟩,⟨Z1349,(R Z5480 u127 127),Z1349,Z1349⟩,⟨Z2194,Z6148,Z2194,Z2194⟩,⟨Z3530,Z6896,Z3530,Z3530⟩⟩,⟨⟨Z653,(R Z5075 u84 84),Z653,Z653⟩,⟨Z1574,(R Z5623 u124 124),Z1574,Z1574⟩,⟨Z2428,Z6352,Z2428,Z2428⟩,⟨Z3722,(R Z7198 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u115 115),(R (R Z5231 u93 93) u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5817 u114 114),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2950 121),Z6544,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4644 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5378 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6020,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3359,Z6744,Z3359,Z3359⟩⟩,⟨⟨Z531,Z4981,Z531,Z531⟩,⟨Z1387,(R (R Z5508 u124 124) u127 127),Z1387,Z1387⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨Z3574,(R Z6934 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5102 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1623,(R (R Z5648 u117 117) u124 124),Z1623,Z1623⟩,⟨Z2463,Z6384,Z2463,Z2463⟩,⟨Z3783,Z7308,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4340,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1044,Z5270,Z1044,Z1044⟩,⟨(R Z1918 u117 117),(R (R Z5843 u115 115) u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6584,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4706 u115 115) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5406 u114 114) u124 124),Z1222,Z1222⟩,⟨(R u100 Z2074 100),Z6062,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3439,(R Z6786 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z555 12),(R Z5019 u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u12 Z1404 12),(R (R Z5549 u93 93) u124 124),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2261 12),(R Z6234 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3632,Z7042,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z771 12),(R Z5140 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1695 65),(R Z5737 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6420,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3840,(R Z7413 u80 80),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4084,Z7592,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R Z5172 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),(R Z5773 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2836,Z6472,Z2836,Z2836⟩⟩,⟨⟨Z288,(R Z4462 u124 124),Z288,Z288⟩,⟨Z1108,(R (R Z5303 u115 115) u117 117),Z1108,Z1108⟩,⟨(R Z1974 u110 110),Z5964,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u64 Z3219 64),Z6640,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4920 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5442 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨Z3501,Z6884,Z3501,Z3501⟩⟩,⟨⟨Z620,(R (R Z5059 u84 84) u93 93),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5582 u93 93) u117 117) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z6310 u80 80),Z2401,Z2401⟩,⟨Z3691,Z7096,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4164 u84 84),Z7822,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u114 114),Z5199,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1851 100),(R Z5796 u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6514,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4590,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5343,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5996,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,Z6700,Z3322,Z3322⟩⟩,⟨⟨(R Z487 u76 76),Z4955,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1363,(R Z5487 u127 127),Z1363,Z1363⟩,⟨Z2206,Z6156,Z2206,Z2206⟩,⟨Z3546,Z6903,Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5080 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1584,(R Z5630 u124 124),Z1584,Z1584⟩,⟨Z2434,Z6360,Z2434,Z2434⟩,⟨Z3738,Z7206,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z87,(R Z4252 u127 127),Z87,Z87⟩,⟨Z975,Z5237,Z975,Z975⟩,⟨Z1876,(R Z5822 u127 127),Z1876,Z1876⟩,⟨(R u121 Z2954 121),Z6554,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4667 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨(R u100 Z2057 100),Z6032,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3378,Z6754,Z3378,Z3378⟩⟩,⟨⟨(R Z541 u76 76),(R Z4987 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1391,(R Z5514 u93 93),Z1391,Z1391⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3589,Z6949,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5715 u124 124),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6392,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3801,Z7332,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4364 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R Z5276 u127 127),Z1050,Z1050⟩,⟨(R Z1922 u117 117),(R (R Z5849 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3021 57),Z6600,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4717 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R (R Z5413 u117 117) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,Z6793,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z560 12),(R Z5031 u115 115),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1408 12),(R (R Z5557 u93 93) u124 124),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u100 Z2279 100),Z6248,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3642,Z7056,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5147 u84 84) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1703 65),(R (R Z5746 u115 115) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6428,Z2629,Z2629⟩,⟨Z3859,Z7489,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42992 ok42992)
