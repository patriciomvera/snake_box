import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 828753601236353050) (lf 90117)) (node (lf 1335331) (lf 918828887084204072) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 8053850170) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 828750301493461000) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 79174032212100) (lf 3383707) (lf 8781559994178788212768) (lf 79174032212100)) (node (lf 32438747504683) (lf 819749693805723692) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849541) (lf 1144026463994544204) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 475143) (lf 8781559997477323096102) (lf 12013756563)) (node (lf 1466419) (lf 125351036928052) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 134702523547656) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773386943) (lf 8781532961585907662860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1286173) (lf 7527091322972686172188) (lf 7674755369545411149892) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 8412580088802280210486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612367) (lf 134705745166440) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3490139) (lf 7453376403172240179226) (lf 1597573)) (node (lf 1351717) (lf 8053489704) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 8412634137495366893632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638249700) (lf 6494001586253917896712) (lf 15638249700) (lf 15638249700))) (node (node (lf 112710479126669) (lf 819740903416971292) (lf 7305703376888051138596) (lf 112710479126669)) (node (lf 59926672416805) (lf 918828887084318764) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 119853210615892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958517) (lf 7674521151578461880332) (lf 958517) (lf 958517))) (node (node (lf 1252030384766599174) (lf 14630838362) (lf 891813893100847152) (lf 1252030384766599174)) (node (lf 30239992635415) (lf 6443040820) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1103509461450686476) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 6051225691885624573972) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 7527136358968959959068) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421881) (lf 1144014369366638646) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7674566193072293806102) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 7305658338692754096160) (lf 4630585349)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101532530700077006856) (lf 125357211287616) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315693645) (lf 7674638242969750470664) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 125353654517800) (lf 8191246171619522560036) (lf 1187975)) (node (lf 130303739076749) (lf 94564443127852) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 139646433427540) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 7305631306099873546252) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1319063) (lf 17046757502) (lf 936853188446388286) (lf 1319063)) (node (lf 135802505322663) (lf 126450682986548) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867210) (lf 909815093914058784) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 7674566191972782178324) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 8412634117704157593628) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 139650191573046) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076773038304280644) (lf 6493920521460625080328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 882806692101259286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3408249) (lf 7305766425083811184672) (lf 1105927)) (node (lf 126456052375686) (lf 139646433132584) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921925) (lf 688200) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 8560172030501967134728) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 6442876939) (lf 909828290939273254) (lf 11879587985)) (node (lf 7449600047) (lf 864791188308672564) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199888) (lf 983136) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941725) (lf 7010555458514021908492) (lf 1941725) (lf 1941725))) (node (node (lf 32437673631771) (lf 8412490002516081475612) (lf 999913478834339920) (lf 32437673631771)) (node (lf 12953559213) (lf 15435874356) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1103492970789290026) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 7453277320681902964756) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 1035913683048071196) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1026932871938015290) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457347) (lf 8781541974282720559126) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 7453250302382673575962) (lf 286727)) (node (lf 2886000675) (lf 11543085096) (lf 2886000675) (lf 2886000675)) (node (lf 125357547602052) (lf 1144039658134208570) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266394278) (lf 7674566185375712411656) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 3539327) (lf 6272640672762163413028) (lf 614411)) (node (lf 10994520702001000833034) (lf 981879282806980652) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130305886871693) (lf 1026932871938179148) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 1026926274868150279) (lf 8560081977201117233194) (lf 46732801122323)) (node (lf 3557187603) (lf 139646432919604) (lf 3557187603) (lf 3557187603)) (node (lf 1728711) (lf 909801899371872264) (lf 1728711) (lf 1728711)) (node (lf 1153061708313116862) (lf 8781541968785162420236) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 8781587036667273412678) (lf 18143888187405)) (node (lf 140200551833759) (lf 100063611781174) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144036915530023070) (lf 909831586588475454) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227943) (lf 8191264177221939052564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3244383) (lf 8560199061995336056858) (lf 1597575)) (node (lf 29140078370853) (lf 100061195714600) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 105559559405632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908964) (lf 7305658325498614562824) (lf 1908964) (lf 1908964))) (node (node (lf 112711552966797) (lf 85770967449628) (lf 855785095276511268) (lf 112711552966797)) (node (lf 11068532859376786292772) (lf 11543199788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 1144034160575987796) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282224791) (lf 1106016) (lf 7305793455477668479024) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 139646433034292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 1103489670912180246) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 7010456383720266088468) (lf 3383707) (lf 3383707))) (node (node (lf 6936696433977169445004) (lf 8412580074508629049372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 9371927874227233570870) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 6124949611188743929864) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 7453223278585886048278) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 7453250305681208459296) (lf 2483200005)) (node (lf 56628003282983) (lf 125351037042728) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500821782538) (lf 139650862661696) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941733) (lf 891813890416492552) (lf 1941733) (lf 1941733))) (node (node (lf 1695883) (lf 1138728) (lf 8560226089090658467876) (lf 1695883)) (node (lf 8707709976289488486540) (lf 981879283209945132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 119854821277786) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 8781370831999322030092) (lf 1007675) (lf 1007675))) (node (node (lf 10805747849) (lf 864776894657396764) (lf 936856486981271620) (lf 10805747849)) (node (lf 9076653869361651925142) (lf 119853210615860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 909817292534661156) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 7453223277486374420500) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 981870486714220572) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 105558753935418) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 7305577260705321746440) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522875) (lf 1044936278686892054) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3506553) (lf 7674728328156437577760) (lf 581639)) (node (lf 57727112241189) (lf 126450683084840) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 786504) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 8560181037701221892104) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 425995) (lf 1071957877524906022) (lf 1204243)) (node (lf 35737416622121) (lf 981884780365135924) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027423888) (lf 9371981942711529554020) (lf 14027423888) (lf 14027423888)) (node (lf 2089087) (lf 8560081960708442816524) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 864776894657495068) (lf 7305793463174249873470) (lf 50031738707987)) (node (lf 35738356244535) (lf 100060390441014) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 891813891221798932) (lf 3293467) (lf 3293467))) (node (node (lf 1297071879269629980) (lf 8486529180390187106332) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 8338874188302428700867) (lf 6443139130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 8559964864919107715080) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 8560226081394077073430) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 891813891624452122) (lf 286739)) (node (lf 12013838499) (lf 3892740136) (lf 12013838499) (lf 12013838499)) (node (lf 43435608825923) (lf 139646433427514) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755045) (lf 6272631650169745866760) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1663115) (lf 9060483083) (lf 7453232293481722200100) (lf 1663115)) (node (lf 1417261) (lf 94566053478444) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 125358016593996) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 1138760) (lf 7453340383171314171946) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 981890277923356724) (lf 12282388627) (lf 12282388627)) (node (lf 2023623) (lf 1103509461182251016) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 8560226075896518934540) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 864776894657544220) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287656606) (lf 918834385984782390) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 1103509465208782916) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457321) (lf 8781695095570539806740) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3408225) (lf 6493992592248802672672) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 100063611633704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1144019866924777536) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040681643) (lf 6494019600652427411464) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046286980976582794) (lf 1144000076588236828) (lf 999900283352629284) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 8412580083304722071596) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 8053850196) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 7305604284502109274124) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 15301640199) (lf 7674737344151785357360) (lf 12282159251)) (node (lf 101717107957927) (lf 1026932871938015284) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 909811794976522266) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 9371810766343270563868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744801) (lf 1144014369366736950) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430972003) (lf 7231754255613330292744) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 7453277327278972731424) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 112156629106728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 112156629106760) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 1044936277747367944) (lf 15906676909) (lf 15906676909))) (node (node (lf 927828394321723526) (lf 981879286095626284) (lf 828759099599880230) (lf 927828394321723526)) (node (lf 3288719399) (lf 1144008871808598060) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 14630715482) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711434936395595868) (lf 7674584201973245181964) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220745) (lf 981870486713860124) (lf 909835988728627270) (lf 1220745)) (node (lf 12953526455) (lf 125351037239348) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 101166210785318) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 7305658332095684329492) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 10469670940) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 12885426234) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 5682272789415183171592) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 7674701301061115166742) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3375485) (lf 7453376406470775062560) (lf 1630343)) (node (lf 26940786647049) (lf 1035953265466703912) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 126451891093576) (lf 59928820162573) (lf 59928820162573)) (node (lf 974947) (lf 8560199052099731406856) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 918834388870463542) (lf 7674728331454972461094) (lf 5570224147)) (node (lf 1369129474381430828) (lf 12214255668) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5704933395) (lf 139653412798566) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544902398014) (lf 909828289194442764) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120407194837147) (lf 981870486713958428) (lf 7674737351848366751806) (lf 120407194837147)) (node (lf 34638576148511) (lf 100062001053750) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 134702926594110) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 7305766418486741418004) (lf 3490077) (lf 3490077))) (node (node (lf 10805829789) (lf 10469965852) (lf 10805829789) (lf 10805829789)) (node (lf 46734412128323) (lf 139646433132602) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 7305604282303086018568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 6272613645666841002010) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7453340374375221149722) (lf 1106053)) (node (lf 15235080355) (lf 119852807651368) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 1144019866924679232) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 7453223270889304653832) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887797112474035109892) (lf 774704907143184412) (lf 7010528450110397169700) (lf 9887797112474035109892)) (node (lf 24741897609229) (lf 819749696624312364) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9371981929517390020684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 8559955859918876213260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85771907383428) (lf 13690830855) (lf 7674755355251759988778) (lf 85771907383428)) (node (lf 1387172460461703188) (lf 105561169854516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005335) (lf 1103478675124649996) (lf 14967005335) (lf 14967005335)) (node (lf 3252619) (lf 7305586274501646270484) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 85768349892636) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 100062001266742) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1103509465611436106) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7674539171474529533974) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3539297) (lf 7674584212968361459744) (lf 1089541)) (node (lf 125355869642914) (lf 6442926120) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 1026926274868412480) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857723052202) (lf 828759097586614280) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 647199) (lf 112159246352424) (lf 7305793448880598712356) (lf 647199)) (node (lf 97318390243469) (lf 918828888426643500) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1144039658134208596) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 6272613637970259607564) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 15436177510) (lf 8560226095687728234544) (lf 12416376981)) (node (lf 135802102669479) (lf 1144026463994478644) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 134702523744288) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 10469572636) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 9371972910223507357750) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430971973) (lf 5534689829625983565832) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 7010555464011580047382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 909828290536620064) (lf 13221601413)) (node (lf 127005875298467) (lf 119852807913512) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 1144026463994478664) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291503) (lf 7674701293364533772296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 112159514787892) (lf 8560081975002093977638) (lf 14026940557)) (node (lf 4228243499) (lf 126455380754476) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525640) (lf 125352379449440) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2105533) (lf 7674593209172499939340) (lf 2105533) (lf 2105533))) (node (node (lf 1515681) (lf 1144000075715117084) (lf 936859785516154954) (lf 1515681)) (node (lf 11585104751532957909034) (lf 139646433230900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 909818392046288934) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 7453250299084138692628) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 8412697168098940895260) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 139646433034298) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 6272568599774962565128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 8560172038198548529174) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 3473789) (lf 8781541979780278698016) (lf 9740205152082650513412)) (node (lf 10920940892388331929636) (lf 15435874344) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939109294114897932) (lf 112156629172300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007699) (lf 8781587002582412951560) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 100064887046198) (lf 8560181054193896308774) (lf 14161191059)) (node (lf 12886352044) (lf 112155286782004) (lf 12886352044) (lf 12886352044)) (node (lf 1728659) (lf 1103472077786349576) (lf 1728659) (lf 1728659)) (node (lf 141304358756543) (lf 7305793435686459179020) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8043492070650799079562) (lf 85769960456220) (lf 8560199081786545356862) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 1144014369366425654) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357382577569822) (lf 134703731900490) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 7453367392674450538516) (lf 3244321) (lf 3244321))) (node (node (lf 12953329821) (lf 819749693805658152) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 119854821228602) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 6051252706886319079432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 7453205266386399789082) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7305658335394219212826) (lf 155653)) (node (lf 2617548835) (lf 94563637493800) (lf 2617548835) (lf 2617548835)) (node (lf 125358017388738) (lf 139646433230906) (lf 125358017388738) (lf 125358017388738)) (node (lf 131407143297191) (lf 7231844327605877866504) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 3408255) (lf 8560226086891635212320) (lf 106507)) (node (lf 32438747488291) (lf 864785690750517292) (lf 32438747488291) (lf 32438747488291)) (node (lf 130305886871749) (lf 981896875395989580) (lf 130305886871749) (lf 130305886871749)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 475147) (lf 8560226090190170095654) (lf 14161240211)) (node (lf 3691421747) (lf 126450682773556) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 101164197568520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153061708850118878) (lf 7453376395475658784780) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143888236565) (lf 819740899725983772) (lf 8560226106682844512324) (lf 18143888236565)) (node (lf 106115691372703) (lf 864791192066850870) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612319) (lf 127555697860712) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 8560181044298291658772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3539291) (lf 7674737332057157451802) (lf 1138823)) (node (lf 29139809902627) (lf 139646432870440) (lf 29139809902627) (lf 29139809902627)) (node (lf 13893165251) (lf 112163071557696) (lf 13893165251) (lf 13893165251)) (node (lf 15638249700) (lf 828753600028393480) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552868493) (lf 864776899690758172) (lf 7453277329477995986980) (lf 112711552868493)) (node (lf 59926672416781) (lf 94563637608492) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1026940568519524436) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 8559964867118130970636) (lf 2007269) (lf 2007269))) (node (node (lf 1252030385236402182) (lf 14630871130) (lf 909828291610361904) (lf 1252030385236402182)) (node (lf 34638307581975) (lf 125351037042740) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189211) (lf 134702523645972) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 6125012668180596998164) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682637) (lf 864776895999770652) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421873) (lf 981884780768084022) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 5534653800828964536328) (lf 15369789603) (lf 15369789603)) (node (lf 3522863) (lf 8560009908611962896406) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 7453232291282698944544) (lf 1409392645)) (node (lf 1368103) (lf 12885426216) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1026926276210622528) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 8560081958509419560968) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302673) (lf 126453166161960) (lf 8560181053094384680996) (lf 1302673)) (node (lf 6936768500368374268044) (lf 1026915279752036396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1026940568519573594) (lf 14966972619) (lf 14966972619)) (node (lf 206716307144808) (lf 7453205258689818394636) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12416376969) (lf 774704900767809564) (lf 1044939579503476798) (lf 12416376969)) (node (lf 135802505322647) (lf 688180) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867162) (lf 1103509462792863776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 8560009907512451268628) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 1144014369366933558) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678076773038304280612) (lf 828743704423596040) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 891813891356016662) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3424633) (lf 7453340377673756033056) (lf 73735)) (node (lf 1035927981061849222) (lf 119853210615848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 1026940568519524424) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538181550126) (lf 7453376393276635529224) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027071633) (lf 125351036878855) (lf 936849888703545382) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 100060390408244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912791199888) (lf 17046683744) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941693) (lf 7231916387398939181068) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 1044949475108126800) (lf 50031738724379)) (node (lf 12953559197) (lf 983092) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 909820591472197674) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 7674638249566820237332) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749213) (lf 10469769244) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235342531) (lf 13690830906) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 7453160220494521352200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 7674755344256643710998) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 7305703371390492999706) (lf 155659)) (node (lf 3422871587) (lf 94566053412904) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878448541828) (lf 15435874362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 8191075019440519381000) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 9060024331) (lf 6494001601647080685604) (lf 1155211)) (node (lf 10994520702000933650442) (lf 94564442865708) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301381) (lf 13690994764) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465157) (lf 12886040640) (lf 891813892698193962) (lf 29139004465157)) (node (lf 3959873587) (lf 105557948629044) (lf 3959873587) (lf 3959873587)) (node (lf 1827015) (lf 1103492968507588616) (lf 1827015) (lf 1827015)) (node (lf 1148553160883421374) (lf 7674755338759085572108) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 51129505521685) (lf 100066027552796) (lf 8560289158177139441734) (lf 51129505521685)) (node (lf 105565935550622) (lf 1144014369366540342) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690051105) (lf 1103509464806129726) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 8560226080294565445652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3277151) (lf 8781559990880253329434) (lf 1204363)) (node (lf 55528357437477) (lf 1026920777309929512) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 1026926274868314176) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960203) (lf 7453232278088559411208) (lf 16040960203) (lf 16040960203))) (node (node (lf 6346382602072256233604) (lf 1026906483658555399) (lf 891813892295540772) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 1144008871808286764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 125351037239380) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 6493947545257412608012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302679) (lf 1138784) (lf 7453367408067613327408) (lf 1302679)) (node (lf 11437512784544503578646) (lf 112155823800372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 1103490770423824406) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 7305604288900155785236) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 8486367050803601473564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744825) (lf 1026920777310273590) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859779) (lf 6272523563778688778248) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 7674584207470803320854) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 7010555469509138186272) (lf 4630683653)) (node (lf 56628540153895) (lf 589864) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 1144019866925072448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941709) (lf 909828288926007304) (lf 1941709) (lf 1941709))) (node (node (lf 1302663) (lf 9060679720) (lf 6494019617145101828134) (lf 1302663)) (node (lf 8707709974640019669132) (lf 119858310889516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 1144034160576036954) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 6272631652368769122316) (lf 1007725) (lf 1007725))) (node (node (lf 12416458901) (lf 85766739132444) (lf 999906881764573252) (lf 12416458901)) (node (lf 9076626847213796245654) (lf 1026940568519524404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 909817292937314340) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 7674584206371291693076) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 85768350105628) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 981890277923356730) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 7453151213295266594824) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162431) (lf 1071957876451164182) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122439) (lf 3539321) (lf 8191237162221244547104) (lf 1122439)) (node (lf 26940786663433) (lf 786472) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688525) (lf 139646433230920) (lf 51132458688525) (lf 51132458688525)) (node (lf 140203773452495) (lf 8781541966586139164680) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 1138740) (lf 7453340380972290916390) (lf 1543675923)) (node (lf 35737416605737) (lf 100062001020980) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 15301804132) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 855785093665898508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 85766739230748) (lf 7453367415764194721854) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 918834384642457654) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 1103490772168654896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 909828289731313684) (lf 3375389) (lf 3375389))) (node (node (lf 1297089471455674396) (lf 125354795368476) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1613893) (lf 125351037141050) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 5903651732698609958920) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 8560289131788860375062) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 909828290133966874) (lf 548883)) (node (lf 15235063971) (lf 105557411659816) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 105559559307328) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498665) (lf 6493992579054663139336) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 1105931) (lf 7674593222366639472676) (lf 1155085)) (node (lf 26941055131685) (lf 1144008871808237612) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1026932873280389196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 112159514853452) (lf 7453367404769078444074) (lf 10182981046450943836164)) (node (lf 100067571941522) (lf 105559559241780) (lf 100067571941522) (lf 100067571941522)) (node (lf 1630359) (lf 666609718516678668) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 8781587004781436207116) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875768844) (lf 918820090991296540) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 139650796011678) (lf 8412634131997808754742) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457348640) (lf 1103509465343000646) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162411) (lf 5903651740395191353366) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3440993) (lf 828752502127362080) (lf 1597587)) (node (lf 125905692565667) (lf 105557411708968) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 981890278326222912) (lf 44535120453641) (lf 44535120453641)) (node (lf 15235375275) (lf 7010528434717234380808) (lf 15235375275) (lf 15235375275))) (node (node (lf 7527046286980775231620) (lf 9328558120) (lf 1044936279626416164) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 105564659515436) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 139646433230932) (lf 6375989319) (lf 6375989319)) (node (lf 2089207) (lf 7453178237092054122508) (lf 2089207) (lf 2089207))) (node (node (lf 12282224791) (lf 15301640203) (lf 8560181059691454447664) (lf 12282224791)) (node (lf 105015777091751) (lf 1035940071326974004) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1103492969715548186) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 6125039689778361270292) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 918820090991411228) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171377) (lf 8486529194683838267446) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139264581) (lf 7305541231908302716936) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 7453232285785140805654) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 7674638256163890004000) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1026932871938015272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1026932871938015304) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 1071957875511640072) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 94567060471852) (lf 7305703377987562766374) (lf 9731940489)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 139652607492186) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 8560027917512914272268) (lf 2105589) (lf 2105589))) (node (node (lf 1515669) (lf 85768349745180) (lf 936857586492899398) (lf 1515669)) (node (lf 12886417590) (lf 126450683084852) (lf 12886417590) (lf 12886417590)) (node (lf 6241869853) (lf 134702523793446) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 7453232284685629177876) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 85769960718364) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 105561169854522) (lf 6644359235) (lf 6644359235)) (node (lf 9003074085041039229124) (lf 5903633718300100444168) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3391869) (lf 7674737335355692335136) (lf 1122313)) (node (lf 57727649128485) (lf 15301640232) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 983112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 8781559980984648679432) (lf 974931) (lf 974931))) (node (node (lf 5570256915) (lf 100064886947894) (lf 7453376409769309945894) (lf 5570256915)) (node (lf 1369129474381430824) (lf 100063611633716) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107586627) (lf 17046683768) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544365527102) (lf 936849886958714892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407060603027) (lf 85768349843484) (lf 8560181067388035842110) (lf 120407060603027)) (node (lf 69823216705591) (lf 1026920777309962294) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 134703329247300) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 7453340371076686266388) (lf 3522845) (lf 3522845))) (node (node (lf 106113677910173) (lf 139648446742556) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 119853210615866) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 7453178234893030866952) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 828750302701420570) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7305793443383040573466) (lf 1138821)) (node (lf 12013887651) (lf 6442876968) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 918839882737614912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 7674584199774221926408) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797121270128132100) (lf 85765396856839) (lf 7453250307880231714852) (lf 9887797121270128132100)) (node (lf 59926403964965) (lf 8412535047308448284716) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 13691191372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991349) (lf 8781316788803793485836) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 688135) (lf 8191264189316566958122) (lf 1237015)) (node (lf 11363716796102272647188) (lf 1144019866924613684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577716423) (lf 134702523580428) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 7453160227091591118868) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 10469457948) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 1026920777310175286) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 1103509466014089296) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 8559982887014198624278) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3391845) (lf 8560027928508030550048) (lf 872488965)) (node (lf 1026915284114751620) (lf 125351036928040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 12885688384) (lf 57729259970569) (lf 57729259970569)) (node (lf 129757540335786) (lf 7231916385199915925512) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647215) (lf 5637472263) (lf 7453367401470543560740) (lf 647215)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 15435874388) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 6493974566855176880140) (lf 2023607) (lf 2023607))) (node (node (lf 1237141) (lf 1106040) (lf 882809992917844030) (lf 1237141)) (node (lf 105015642841255) (lf 119852807913524) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 855771897982861344) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 1144000075715379228) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 126456051843126) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930430971941) (lf 5682263782215928414216) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 7305703369191469744150) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 936849888300892192) (lf 11074183301)) (node (lf 100066766635142) (lf 6443139112) (lf 100066766635142) (lf 100066766635142)) (node (lf 14698504387) (lf 119852807913544) (lf 14698504387) (lf 14698504387)) (node (lf 1648386740300070958) (lf 7305793433487435923464) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10805715081) (lf 9328820276) (lf 855785095410728998) (lf 10805715081)) (node (lf 7449468971) (lf 11543707692) (lf 7449468971) (lf 7449468971)) (node (lf 1513262256791076940) (lf 1144039658134208608) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007277) (lf 828755799320117260) (lf 2007277) (lf 2007277))) (node (node (lf 1515657) (lf 774704901304713244) (lf 999910180299456586) (lf 1515657)) (node (lf 11585104751532957909018) (lf 15301640244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 909818392448942118) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7010555462912068419604) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 119857237147676) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 112155823800378) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041038983332) (lf 6493929528659879837704) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 7674737329858134196246) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 7674755349754201849888) (lf 9740205152082650513412)) (node (lf 10920940892388331913224) (lf 1144040757645852712) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082885) (lf 1026932871938080844) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 8560289124092278980616) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 7674755353052736733222) (lf 10403111059)) (node (lf 11879678096) (lf 5637619764) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 1103473177297993736) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388959) (lf 7453367388276404027404) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981871590655615114) (lf 1144000075715215388) (lf 7674737355146901635140) (lf 981871590655615114)) (node (lf 96111964126363120197550110) (lf 864791188845625398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 111063023444042) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 7674728321559367811092) (lf 3277089) (lf 3277089))) (node (node (lf 106113677893777) (lf 94561892663336) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 1144034160575987770) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 6125039683181291503624) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 6272631660065350516762) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7453232287984164061210) (lf 286725)) (node (lf 2885984291) (lf 94564442800168) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 15301640250) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805189808295) (lf 7305631303900850290696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 3441023) (lf 8781587015776552484896) (lf 221195)) (node (lf 90067113590792198824411146) (lf 918828887084269612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 8412697194487219961932) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 6124985642184786214924) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1138746) (lf 8781587019075087368230) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 475188) (lf 3959857203) (lf 3959857203)) (node (lf 12544308438262509764628) (lf 1103489669972656136) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153061708850118846) (lf 7674737324360576057356) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 18143888236557) (lf 8043600157037493141532) (lf 8560289157077627813956) (lf 18143888236557)) (node (lf 140200686117047) (lf 1035927976699035702) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587343) (lf 909831586185822270) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 8781541973183208931348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3162463) (lf 7674755346455666966554) (lf 1204359)) (node (lf 29140078338083) (lf 100059450884136) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 918839885153534016) (lf 15503777987) (lf 15503777987)) (node (lf 15638249700) (lf 7010510420318724866056) (lf 15638249700) (lf 15638249700))) (node (node (lf 95118293049477) (lf 85770967351324) (lf 7674638258362913259556) (lf 95118293049477)) (node (lf 59926403915789) (lf 981879282807029804) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465227) (lf 14630469716) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 125351037239303) (lf 1044936280431722544) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 589876) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 1103509461987557396) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 6272586620770541846548) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 8043645193033766928412) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 8412697182392592056374) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892579) (lf 5682227753418909384712) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 6272631657866327261206) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 7674593220167616217120) (lf 2483134469)) (node (lf 25841275035683) (lf 112155286896680) (lf 25841275035683) (lf 25841275035683)) (node (lf 99739700883462732043010058) (lf 9371972915721065496640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 855785093397463048) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695889) (lf 327687) (lf 7674755351953225105444) (lf 1695889)) (node (lf 8707709976289488486564) (lf 11543412780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 1035947767908532314) (lf 16040714443) (lf 16040714443)) (node (lf 1040507) (lf 7674566187574735667212) (lf 1040507) (lf 1040507))) (node (node (lf 1237129) (lf 85765396955164) (lf 891820490707484740) (lf 1237129)) (node (lf 7010591510958326464662) (lf 8053751860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253801626) (lf 1103478676735262756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 8781370836397368541204) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 918820093944234012) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 105557948629050) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598678058756990325784612) (lf 7010429355525432049672) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 909828289865531414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3449251) (lf 7674701306558673305632) (lf 188423)) (node (lf 26940786663461) (lf 14630469672) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 14630469704) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 7674737322161552801800) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 125353654517812) (lf 999900283486847014) (lf 14027202705)) (node (lf 1450033) (lf 918834384642424884) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 139646433427552) (lf 114912791199888) (lf 114912791199888)) (node (lf 1810621) (lf 7305703363693911605260) (lf 1810621) (lf 1810621))) (node (node (lf 32437673615379) (lf 819740897712701468) (lf 1044957171689521246) (lf 32437673615379)) (node (lf 12684992669) (lf 17046683700) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1103509463463952426) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293663) (lf 85769960816668) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 112158239719482) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7674521149379438624776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 8560199059796312801302) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 7453277323980437848090) (lf 286731)) (node (lf 11208532131) (lf 1144008871808172072) (lf 11208532131) (lf 11208532131)) (node (lf 125358017388676) (lf 983098) (lf 125358017388676) (lf 125358017388676)) (node (lf 9076870067985174806694) (lf 8560009900915381501960) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 100064618266635) (lf 828753601907441700) (lf 1269899)) (node (lf 11611234467) (lf 1035922479140732972) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 112158239883340) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1144019866924613643) (lf 909828291207708714) (lf 46732801187861)) (node (lf 3691405331) (lf 918839882200645684) (lf 3691405331) (lf 3691405331)) (node (lf 2023647) (lf 909801899774525448) (lf 2023647) (lf 2023647)) (node (lf 17249067201) (lf 8191264172823892541452) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164982626875818004) (lf 819740902141902876) (lf 8560289163674697580624) (lf 10478164982626875818004)) (node (lf 139650863194294) (lf 918834385179476022) (lf 139650863194294) (lf 139650863194294)) (node (lf 53332689952801) (lf 1103490773510832196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 8781587009179482718228) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3318163) (lf 6125057710773940551712) (lf 1335435)) (node (lf 55528894308389) (lf 1035927976698888232) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 12885590080) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878283) (lf 7674593206973476683784) (lf 16040878283) (lf 16040878283))) (node (node (lf 7526974222789667537028) (lf 10470121500) (lf 909828290805055524) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 864785692092792876) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 126450683084884) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 828747003226963980) (lf 8523800631) (lf 8523800631))) (node (node (lf 1499287) (lf 9060679776) (lf 7674728336952530599984) (lf 1499287)) (node (lf 11437512784544503480342) (lf 981896874993221684) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961242) (lf 1103509462121775126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 105563585773596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 12214599734) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859747) (lf 6493884492663606050824) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 8560027923010472411158) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 7231916398394055458848) (lf 9463472261)) (node (lf 56628003266595) (lf 8053653544) (lf 56628003266595) (lf 56628003266595)) (node (lf 120410416455883) (lf 112155823800392) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 936849886690279432) (lf 1941677) (lf 1941677))) (node (node (lf 1695879) (lf 819749699509993516) (lf 828755801064947750) (lf 1695879)) (node (lf 8707709976289488437388) (lf 1026915279752134700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 125358956118106) (lf 1712209) (lf 1712209)) (node (lf 1007709) (lf 7305649320498383061004) (lf 1007709) (lf 1007709))) (node (node (lf 1319061) (lf 918820090991149084) (lf 1044942878038360132) (lf 1319061)) (node (lf 9076653869361651826838) (lf 14630469684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 1103509463061299236) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 8560027921910960783380) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1026906483659014172) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 105559559241786) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 7674512142180183867400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 7305766419586253045782) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8560172043696106668064) (lf 1237127)) (node (lf 57727649128487) (lf 8053850152) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 15301640264) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017630414) (lf 7674755336560062316552) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1812111379) (lf 864791193341919286) (lf 7305793449980110340134) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 1026920777309929524) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107603027) (lf 139653278580836) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 882806691430170636) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590831888008332066826) (lf 918820090991247388) (lf 7674728344649111994430) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 100061195747382) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1103496269726875696) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 936849887495585812) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207516225564) (lf 9371972895929856196636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 42336097181763) (lf 688186) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726957799) (lf 6125012661583527231496) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 6051252716781923729434) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 936849887898239002) (lf 548899)) (node (lf 11476983971) (lf 112155286732840) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 12885491776) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 828752500516749320) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 85764591550471) (lf 8560036937906308562980) (lf 42334217805837)) (node (lf 26941055131661) (lf 819749695819005996) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 9371972922318135263308) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7674512144379207122956) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 981896878281670732) (lf 7453376411968333201450) (lf 10537312403)) (node (lf 29140480991253) (lf 1026926274868150324) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 1103463281961631756) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 8560289126291302236172) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 85767544586268) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 936859781019861066) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195179) (lf 7305604289999667413014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7305649331493499338784) (lf 1597603)) (node (lf 125905692565637) (lf 5637619752) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 119859653066816) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857723248842) (lf 7305676339897124077576) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 253963) (lf 100059182333963) (lf 7305766427282834440228) (lf 253963)) (node (lf 95119232770189) (lf 11543314476) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1035953265466703956) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 6051252709085342334988) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805764245) (lf 15301959780) (lf 7674755358550294872112) (lf 10805764245)) (node (lf 105015777091735) (lf 13690830900) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439179) (lf 909811795379175450) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 6272613642368306118676) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 85768350007324) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 125356540198966) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162520133) (lf 7453115184498247565320) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506485) (lf 7674593214670058078230) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 855785095008075808) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 13690830888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 13690830920) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 7305766411889671651336) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 11543863340) (lf 7453277330577507614758) (lf 10805715085)) (node (lf 7449485359) (lf 1026915281094344748) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1035953265466703968) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 828753600296828940) (lf 2105581) (lf 2105581))) (node (node (lf 12416458889) (lf 1026906483658653724) (lf 999907981276201030) (lf 12416458889)) (node (lf 34638576050203) (lf 786484) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 101166210834470) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 7674593213570546450452) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1144000075715477532) (lf 12819095707) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 589882) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229092) (lf 6051207670890045292552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375425) (lf 7453367393773962166294) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188972292462395396) (lf 3416479) (lf 8191246169420499304480) (lf 1188972292462395396)) (node (lf 57727112224777) (lf 125352379449384) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 17046683720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974899) (lf 8191291192222633558024) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 7674737338654227218470) (lf 10403094675)) (node (lf 106114751766673) (lf 1144014369366392884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 134705744666728) (lf 1794259) (lf 1794259)) (node (lf 141304358953151) (lf 1044936278015803404) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120407194820755) (lf 1026906483658752028) (lf 7674755366246876266558) (lf 120407194820755)) (node (lf 69823216705567) (lf 12214288438) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913153249393756454942) (lf 134703463465030) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 8560145015501272629268) (lf 3178785) (lf 3178785))) (node (node (lf 12953329823) (lf 1144000075715772444) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 1026940568519524410) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 7674539163777948139528) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 7010483408616565243930) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7453367395972985421850) (lf 1204357)) (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 8043699256020504772672) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139051561) (lf 8560027915313891016712) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9887797121271134789642) (lf 85765396856843) (lf 8560054952304818077732) (lf 9887797121271134789642)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 139651667968076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 5682272791614206427148) (lf 958565) (lf 958565))) (node (node (lf 10256632915856606773254) (lf 1106004) (lf 8560199070791429079082) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 112155286896692) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966907031) (lf 909804098395127820) (lf 14966907031) (lf 14966907031)) (node (lf 3318163) (lf 7674521155976508391444) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 85769960505372) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1035927976699134006) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1103509466953613406) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 7305631311597431685142) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 6494001599448057430048) (lf 1409359877)) (node (lf 125355399856260) (lf 475176) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874249) (lf 105561170116672) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857051963562) (lf 7305703361494888349704) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9961593105864873558022) (lf 9060384808) (lf 7453376408669798318116) (lf 9961593105864873558022)) (node (lf 130304007577741) (lf 9371864818334892130348) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 983124) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583272) (lf 828750301761896460) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805764233) (lf 983051) (lf 891817192172601406) (lf 10805764233)) (node (lf 100617327796375) (lf 6443139124) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1103490771094913056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7305631310497920057364) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 918820091528314908) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 9371981917422762115126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731139018789) (lf 5903624711100845686792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 7453277321781414592534) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1044936279357980704) (lf 13221666949)) (node (lf 126455045701766) (lf 125351037141032) (lf 126455045701766) (lf 126455045701766)) (node (lf 8043708269824413548682) (lf 6443139144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493358686254) (lf 7453367386077380771848) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 11879456905) (lf 119856096297012) (lf 882806693175001126) (lf 11879456905)) (node (lf 4228243495) (lf 139649520484396) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791076936) (lf 15435874400) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 828750302433935496) (lf 774704903452196892) (lf 1044946176573243466) (lf 828750302433935496)) (node (lf 11585104751532957843482) (lf 125352379449396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 1103509463195516966) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 7231916391796985692180) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 981870488727535644) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 981896874993221690) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8191246163922941165590) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989886728839174) (lf 3539325) (lf 8191264183819008819232) (lf 1188989886728839174)) (node (lf 1400875) (lf 983080) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 13690896460) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 12214951990) (lf 8191264187117543702566) (lf 12013723795)) (node (lf 12886352016) (lf 119852807700532) (lf 12886352016) (lf 12886352016)) (node (lf 14698569875) (lf 1103478674856214536) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 7674728317161321299980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981870491076804746) (lf 819740897981153308) (lf 8560181070686570725444) (lf 981870491076804746)) (node (lf 96114251527134608856825886) (lf 7527136373262611120182) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114587355) (lf 134704134553680) (lf 17114587355) (lf 17114587355)) (node (lf 3293473) (lf 8781532965983954173972) (lf 3293473) (lf 3293473))) (node (node (lf 12953329809) (lf 864785690750451752) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115941660810297348) (lf 125351037239354) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008828350631) (lf 6272613635771236352008) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342667) (lf 6493992588950267789338) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 6494019610548032061466) (lf 548869)) (node (lf 6644080675) (lf 1026915279751708712) (lf 6644080675) (lf 6644080675)) (node (lf 1026932878448541828) (lf 125352379449402) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 7453205256490795139080) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 3506559) (lf 8560289137286418513952) (lf 352267)) (node (lf 10994466657705893576714) (lf 94563637559340) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 119860458373196) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 105562176749632) (lf 7453277332776530870314) (lf 1220629)) (node (lf 3557187619) (lf 8053538868) (lf 3557187619) (lf 3557187619)) (node (lf 1827027) (lf 1103490769484300296) (lf 1827027) (lf 1827027)) (node (lf 1153061708849987774) (lf 8560181039900245147660) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15944730714125) (lf 819740900531290140) (lf 8560226107782356140102) (lf 15944730714125)) (node (lf 140200686117023) (lf 12214403126) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 1103492972131467326) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3211615) (lf 8191264180520473935898) (lf 1335431)) (node (lf 55528894275619) (lf 100060390408232) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 981890277923520576) (lf 15503843527) (lf 15503843527)) (node (lf 1908966) (lf 7231871349203642138632) (lf 1908966) (lf 1908966))) (node (node (lf 112710479093893) (lf 85771235786780) (lf 8560081973902582349860) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 94564442914860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 119854821228628) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237139) (lf 126452897726560) (lf 7453340386469849055280) (lf 1237139)) (node (lf 11437260579116744491030) (lf 8053653556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 134702523662358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 864776896805077020) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 119858981978166) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 5903588682303826657288) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7305649325995941199894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 7305676353091263610912) (lf 4630618117)) (node (lf 30239724216359) (lf 5637734440) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175202411205714526218) (lf 12885884992) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1639370194458083372) (lf 882806691161735176) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1302667) (lf 327691) (lf 8560199067492894195748) (lf 1302667)) (node (lf 8707655931444491223180) (lf 1144008871808499756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 14630518874) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 8560009903114404757516) (lf 1007707) (lf 1007707))) (node (node (lf 1515671) (lf 85765799608348) (lf 909834889216999492) (lf 1515671)) (node (lf 9076653869361651925158) (lf 139646433132596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 134702523777060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 9371864809538799108124) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 918839882200645690) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304034852) (lf 7231790284410349322248) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 936849887629803542) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3473785) (lf 7305793446681575456800) (lf 319495)) (node (lf 22542605918217) (lf 125351037239336) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 125351037239368) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 8191246156226359771144) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 425991) (lf 1044936279760633894) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 100061195714612) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027440272) (lf 126459138850916) (lf 14027440272) (lf 14027440272)) (node (lf 1153055660864929980) (lf 7453277316283856453644) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 50031738740763) (lf 85765799706652) (lf 1071984267011932264) (lf 50031738740763)) (node (lf 1564735) (lf 139646433427508) (lf 1564735) (lf 1564735)) (node (lf 121510666272924) (lf 134702523875376) (lf 121510666272924) (lf 121510666272924)) (node (lf 3277083) (lf 882806691967041556) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 1144000075715575836) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 119852807913530) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 8191029983444245594120) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 8191291199919214952470) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 855785094605422618) (lf 548875)) (node (lf 11476967587) (lf 100059182432296) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 17046683706) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 112159246352395) (lf 7305658340891777351716) (lf 1400971)) (node (lf 94569476931722) (lf 11543150636) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301325) (lf 1144026463994642508) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 1105992) (lf 1044936280029069354) (lf 46732801122309)) (node (lf 12282388643) (lf 105558753935412) (lf 12282388643) (lf 12282388643)) (node (lf 1826967) (lf 1103496267042521096) (lf 1826967) (lf 1826967)) (node (lf 17249059008) (lf 8781559983183671934988) (lf 17249059008) (lf 17249059008))) (node (node (lf 10478164982626875817996) (lf 9371765730346996776988) (lf 8781695128555888640080) (lf 10478164982626875817996)) (node (lf 139650863194270) (lf 8043699250522946633782) (lf 139650863194270) (lf 139650863194270)) (node (lf 53332555735073) (lf 1103496271069052996) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326247) (lf 8560289130689348747284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3342687) (lf 6272631663363885400096) (lf 1597579)) (node (lf 55528894341157) (lf 12214255656) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 105561170018368) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040878251) (lf 8560036922513145774088) (lf 16040878251) (lf 16040878251))) (node (node (lf 7527046280383705464964) (lf 85770967646236) (lf 936849888569327652) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 864785692898099244) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 786516) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7010456379322219577356) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 139647037456480) (lf 7453376415266868084784) (lf 100615985488019)) (node (lf 105015777091763) (lf 112156629106740) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357895706) (lf 1103490770692259866) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939724) (lf 864776898415689756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744817) (lf 100063611977782) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 828739306377019400) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 7305703374689027883040) (lf 10000343173)) (node (lf 56628540203047) (lf 112155823800360) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 981896874993221704) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 999900281473581064) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 94567328596012) (lf 7453250308979743342630) (lf 1695903)) (node (lf 3288719403) (lf 11543511084) (lf 3288719403) (lf 3288719403)) (node (lf 44535523156041) (lf 126458467762266) (lf 44535523156041) (lf 44535523156041)) (node (lf 893021) (lf 7453223273088327909388) (lf 893021) (lf 893021))) (node (node (lf 12416360585) (lf 85767544438812) (lf 1071964475802632260) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 1144034160575987764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1103478676869480486) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 828753600833699860) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 1035913683047972892) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1026926274868150330) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 8559955857719852957704) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277119) (lf 7453340372176197894166) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3219847) (lf 8781532972581023940640) (lf 1368199)) (node (lf 57727112241161) (lf 139646433230888) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 15435874376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 8191264170624869285896) (lf 1007735) (lf 1007735))) (node (node (lf 1812127763) (lf 100064886849590) (lf 7453367402570055188518) (lf 1812127763)) (node (lf 1369121227842879528) (lf 1035927976698888244) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933443) (lf 15436021862) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529086) (lf 891813890684928012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897477251082) (lf 85767544537116) (lf 7453376422963449479230) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 981884780365168694) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 1103509463866605616) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440925) (lf 1044936278552674324) (lf 3440925) (lf 3440925))) (node (node (lf 1297089473536073758) (lf 9371981903129110954012) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 46734143692867) (lf 8053751866) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777095) (lf 828747002958528520) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 6125039693076896153626) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 1044936278955327514) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 5637570600) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 105561169920064) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500754985) (lf 7305649318299359805448) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652997285959254020) (lf 85771235426332) (lf 6494019616045590200356) (lf 9887652997285959254020)) (node (lf 59926672416811) (lf 8043600165833586163756) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 126457528238156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 10537312389) (lf 1026932874555457612) (lf 7674737340853250474026) (lf 10537312389)) (node (lf 1387172460461703204) (lf 12885426228) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967005383) (lf 666609718919331852) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 981870486714007580) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 981884780365381686) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 936859781422514250) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7453178242589612261398) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7453223284083444187168) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 119852807700520) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 9371927879724791709760) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857723248810) (lf 7453250292487068925960) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 385055) (lf 100064886702120) (lf 7453340379872779288612) (lf 385055)) (node (lf 103915460059277) (lf 918828887621337132) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 15301640276) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 6125039685380314759180) (lf 2023655) (lf 2023655))) (node (node (lf 10134659209) (lf 15435874315) (lf 8560199074089963962416) (lf 10134659209)) (node (lf 101717107859607) (lf 112158239719476) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1103509462390210586) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 828750302298767380) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 1026906483658915868) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1026920778652483638) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520101) (lf 7674476113383164837896) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 7453250300183650320406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 891813892027105312) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1144026463994478632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 112158239719496) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291535) (lf 7453340364479616499720) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 100064886702132) (lf 7674638259462424887334) (lf 11879456909)) (node (lf 3154468903) (lf 9371972904725949218860) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292552) (lf 15301640288) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2105565) (lf 7453232280287582666764) (lf 2105565) (lf 2105565))) (node (node (lf 1319049) (lf 10469310492) (lf 1044943977549987910) (lf 1319049)) (node (lf 32439015923739) (lf 8053850164) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 1103490771497566246) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 7305676346494193844244) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 981870487116922908) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8053653562) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 6124994647185017716744) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 7674728322658879438870) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989884648439812) (lf 3441021) (lf 8560181050895361425440) (lf 1188989884648439812)) (node (lf 57727649128457) (lf 1144039658134208552) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 981896874993287244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 8560226073697495678984) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 100064618610742) (lf 8191246172719034187814) (lf 12013707411)) (node (lf 105564995944592) (lf 105557411708980) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 1103458883646619656) (lf 1728707) (lf 1728707)) (node (lf 141304358887615) (lf 7453340366678639755276) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 711654513434574986) (lf 10469408796) (lf 8191264200311683235902) (lf 711654513434574986)) (node (lf 69823216672815) (lf 100063611666486) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357932668928030) (lf 111063023394890) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553))) (node (node (lf 10805813393) (lf 94561490010152) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 14630469690) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 8559982879317617229832) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 7305631313796454940698) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 7674728324857902694426) (lf 1335429)) (node (lf 8338730055520019054755) (lf 426024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 918839883542921280) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500509225) (lf 6272640657369000624136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 85771235524636) (lf 828759099465662500) (lf 95118293082253)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1144026463994839116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958549) (lf 7453160222693544607756) (lf 958549) (lf 958549))) (node (node (lf 1252017190627065862) (lf 119855827910746) (lf 855785096081817648) (lf 1252017190627065862)) (node (lf 1499191) (lf 119852807815220) (lf 1499191) (lf 1499191)) (node (lf 1108007568218308758) (lf 909804098797781004) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326211) (lf 8559964871516177481748) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 1144000075715264540) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 12214501430) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876195) (lf 1103512766159634536) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 7453205264187376533526) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 828753601639006240) (lf 2483101701)) (node (lf 1026915284114751620) (lf 139646432919592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532530700077023300) (lf 1144019866924875840) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1941613) (lf 7453277314084833198088) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 9060483112) (lf 7674737337554715590692) (lf 1187979)) (node (lf 103915460010125) (lf 981879282807242796) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 17046683732) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 7010483400919983849484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416458903) (lf 1138808) (lf 909831590682116158) (lf 12416458903)) (node (lf 105015642742935) (lf 125351037141044) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 909815093511405600) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7453205263087864905748) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 918820092333621276) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 12214796342) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162274341) (lf 6124985639985762959368) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 7674638250666331865110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 7231979448788838760480) (lf 13221798021)) (node (lf 1035927981061849222) (lf 688168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 125351037141064) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 7674728314962298044424) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14026940553) (lf 6442876935) (lf 891813892429758502) (lf 14026940553)) (node (lf 7449468967) (lf 100059450884148) (lf 7449468967) (lf 7449468967)) (node (lf 14027440332) (lf 1144040757645852768) (lf 14027440332) (lf 14027440332)) (node (lf 2007229) (lf 8560054939110678544396) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 8043555121041219354652) (lf 1071967774337515594) (lf 1269787)) (node (lf 11585104749883086422042) (lf 1144039658134208564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 909820591069544490) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 7305703368091958116372) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 1026906483659112476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 112156629106746) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7231799291609604079624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3359103) (lf 8560199065293870940192) (lf 9731907717)) (node (lf 25841543503907) (lf 17046683688) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082829) (lf 112158239785036) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 125351036928007) (lf 8560199068592405823526) (lf 14161207443)) (node (lf 105564995944592) (lf 6442926132) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308438262509879364) (lf 101164197519368) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310257855) (lf 8560172032700990390284) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 981871590588432522) (lf 7084369465202851627036) (lf 8781541999571487998020) (lf 981871590588432522)) (node (lf 96114251527134608588390430) (lf 864791189650931766) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070879) (lf 134705074077790) (lf 14967070879) (lf 14967070879)) (node (lf 3326241) (lf 7453376399873705295892) (lf 3326241) (lf 3326241))) (node (node (lf 864779649745649808) (lf 94562832187432) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 786490) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 6493974564656153624584) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391821) (lf 7453223280784909303834) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p40496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123499cc3d708094cde0318267007e01d299ac35506f54cce95987a8a663018c03b925fa4be1caa997c48d09c14cb613582d10f194cae0318041087601da994c39705e54a162c684dca48f06d406186eb06fe0e5417e478d80c649e4416878d04a200440029246a4f3018c399875d2509095693c8254a64f018c09147cf90961f3a992c39526470a4417b5265a4ca0bda990c3b725d54c7e07781bf010e0d54191816b260e4c7693e8764a4af005c05e92570e294c6e416879a8fcf21743f35319841e0b223f9c7d30fe54c5e1d382fca5274a4c05e531580ae0ad4989c20f046d4c463a280bca38b02f426e91c50e854c3e973839ea61b06040f452b5a56a07a2934c20d24d14c2e031809700ee4c26959873aa60f03bc08e428586aa0a12982c1d5071d4b5e08e92d705114b7634d92dca6070bac1cf530186da0e6297fc2c505964bf606b82fca5f7220c3e1c8750f854be603181b903d2047497bd27d0ef14bd64258798a5e7030c17e52f181c20bf23a0c80f0fa61d02977c79b105a1cfa976c0d725d70ae417b42f185220bc2974c08b01ae0ae494f52e790c61f6238ec71d101d4b9615c82fa8d7f1afc971c6d110c221d4439479190a21e42970c15307814b7e09c813507811c963928816a5bb1a9c35f52db850e49269248796903b21d440e52d9823a4b5e93e879690c7219443152d58e9602f2408c87510214b4e350830506314a6e104929b2479483e1cc87c1a41e1f02968c305062d4b3e0ea8392a59b18448d252cb86160dcc1ad52c981aa48d243fc88110fe4852963c4bf01a14b162658588a587034c93a52c1841a08da956c6a1060a4ab295fc287257b02f492b8794a57721b43c952b9872a0bca95bc85d0f114ad63bc92b390ba1cba958c18303d14a96033826b25494abe032811ea4ef019493b52ad862e47fc1ad52ab91021f02954c0cf07254a06350831724261afa39cd2810e714a9e3ca9281a5020bba952c03d00e94a8e4378738a35348e417747298d061b448d488528de31ca437852a18d361ca490a529f80ae02aa94ec08700ce0824945929b850e1e1c94cc86f0f2949e693c8788a52f019c9455295836e061405e809925271d0c4368736a4eb022c02680aa8e431fcc38ec0bd0e421d32389c7850f1a1c4c38e872b0fe249d2948c74701791c6605e87430e8e1c4c38c872b0fda49d693a8078a51f21743f6528d8f560bba945c20904a54a262f29287879e1082942c07500060472941c05123954a0643787a6a4ff024425c80d0a4f749ec05e527d90ba1d6293dc75924f321743a35277817a1d1c092c7190eb204923d5c71d0f5549d6003841aa4e7015c11b52358116067c91a527190da1d52937c22d151d4936032924ca4db019401f926b80ea48de05e92370e5549a6037833304b5499e4258766a4cb0e540f4526380d601340405243a4861e12930c1bf0239497e3898755023d49764368784a4b721bc3b147e990da1fa292cc0bd0e8e1c643f68418a4af21bc3a25255875a0e3a929c77503d549461ca84a303d202f491b877482f702340bd524f81860bda926c0ef249702f43a392498e321d6408f475b8eb6212c3c55247823a01d4922c755248721b4395524190de1d4291fc71d0f1909063c680bd0e3a1d2a11cc239003e09020bfc08d02fd48f6104825082ff03ec0bf523b85da48e605e87a5246f21b43a1523580aa02aa919c0c3072548c6037820d04b548be35386ef245b466c35e522b804200d411b522980a646e2913c6ef0e5321fc394887190e21b42912c0dd05f5488e2668496a44302340bf519d8d4e46723dfc6bb06a204b418783488e4f1c9c3df51ffa3fe1f0290fc21704321a628f8c3630aca47c2392c72510d14876096834aa437028425052198d52185435e521782c6063290ac6a7240547e68fc87c0a42721843d7c8750f5d1c8e43187230fb20e62908d1d5006d483e39487d4a41b1ab4378520b87360cac904c7d50f7322043dc52078b22204443a8830a40b079c1cd52038d8a1bc23d8c7b107361c8c3ec520190fe47fe44087aca3fb0c648ebc6d123ae1ec2360c69b0d8147ee181824b0651204e43288129037220440d51f99102217a8fbc7230f7a0caa8fac76f23e721943d851f183f602840d751ad8d0e46b28f7c64b0ac2115424b51ed8b2213a643188651065137e26f80c509d147ae356836f065147a600e80330809479e10782b3051d470e1ef91c28f9721b43e551e58e1a0d8437351e380e21adc21451e18fde477e425875aa3bb10a42f485f30d31476e06480cd006d4766368883d23af219443b51d58422084c34c51d3899603428e8c4a509b520964368824a39f12f427351cd80d6037404051cb80d602028e4c0e1238f0edc17e51c590da20128e1c091098211728e0c4bd09ce030c2c451b781220f648db51bf897646f603883d7085146ee25d84e6a37301ac06f8080a36f11ec25c845ca36b1b441cc887310ea1f5a8d9c6530d1246c62b283650dcd46be34491ad86c6159437351ab8a561b4440d91a9910221c28d3c215051d469634d86bf0b86218441dc8751075468e15486d10f42214443c51a18c06098a8cfc54d0a59467635f86ef2337217c8ccc88110fd465e34d861f0d85465634d86ab0d81464e34d86c10cea0c5a8c8c6c906160da41ac4263842a098a35ec69b0d79) (ReplayFast.packedGroup 6 0x21bc3cc876326e10bc63a382f121d6449c80c91111f9e0b4404282090eca418c93a8ef7052a0614143879b105a1cfc04b804325b73dcc96cc14f227d49d680c80ef037e021493a80d305264a0c85b527584120b4403392da8ecb055489f42f185e2403486a91071f7a02140e0835501de019c16e820906464b62178c2f10eca49d48048fb71dba4f6c8248397030a4a6e0e0927325ee07a293ac2d3010e082493a8f971d3e07041aa829505161e6c416873f0ed23f140aa8f9f030a025c001816aa4eb082404382d3038a0c8c93a8eb3052a0a1c9ce87968eb31e5c42e875924e549d619181c50412021c03382d306aa4f823b2c2d3219e40147d98ed7010e07041aa80ef052a0a243cd882d0ed205ac0c28187208605247a942f18eca4a6c80482f11f6d1d56329849685e3070406982d324e61d5443687750f4a4f6c824839703d206041789274a7b70554886529ba5363e5c19181c504120b4c9838ff9072e4f6c9cec85d273a404a9edc08701a61de43cb81e9050e06041489274a73b019c3ac93bf26a3053c796530782aa404a94dc209010e0b4c1aa828b0f2e1e5442e886f0eb21ddc0e092731f8a05547cf839703d2060c0a78f1aa4e707040338323260d1d963b29004a46b03bc3b3c06524911d967d980ef00ca0704867835501a60b4c3b2818124e51d967d980ef00ca07041aa808702d61d943b1885d10de1d643bb9307279205549ce90428e8f4a6c3b390eb224e40648888e571f9e03bc0df8209010a09ac1688067269e3dcc9a892350e8e418a91ac0d5246a0a4496d5351a69e3dcc02a81bf0412021413582d100ce06040cf906326a64cdc03a807d26a242dc02080d9014245ac8ba8433087a45bc8bc83d7275b1744203535381de06fc395886d0eaa047a9a8c07d26a20a1c3ca886f0e8a1ddc05e81eb0946134c2739174a6a301d4020916b00fa022c14880af08be12348ba92d708664d448bb534f81de497e0df806724be4a923a3d3db05a2019c0458291052642dc02b80ab0166036422f917525ae45dc9a7885d0e8e02f425393518a1645ba96bd3ad095216343a1886d100a136a94fc0ef037e02140b693510ec91d9e94d92d721aa433c71590051f66021c1aa81c101de1d9c0b5929f2086060c7a9935300aa021c169828b051208041028291046e424294fc18100c60b4c06a9273a492021c045828b05120814148929f21211d9e1aa808705a61d9c425879905160a241008205052249cc84852d785ba4b5c9e483231f2e3ef46f18fb7010a09ac1aa820905161e5c3ca885d10de1cbc3d393df26523e7a9efc14b254a3c6a9eec0850302067c0b580ed1e354f4e06c84e6a5af0b749ef8df3201a3e5c13581c50f194a6e9ee929b27924b5c86a90cf1c56401476b82d3010e0d5401d829505121e6c416873f012e06140c3904302963d4a96bc32327a63e5a94dd3dd25364f7404281c127be43548678e2b1f663b5c169835500c603bc14a92d6a7bf0704042806705ba4f7c8838fbd06aa08249f0c0ef25b34b6414553df85ba019c0e0808527be0d54104828b0f2e21743ac8789247a09ac9838de2a7bf0b740e08fb71c6e09ac3c653dda1d6449c80c91111cae3bdc1688085041209ac14a93dba54e0a1a94dd0051be64034759900900ce0b741358083052a4a6a9ecd2f505154f5e2c493d589ea151a97ad2f50ecd4f4e04282dd06463ef46f18fb71d3e09ac1aa8209052a4a9c14553d181c6138a9e7d2790fa320b43e8533585ba019c0e09335279648f29e6c6d70dca0efa9e5c78910ba1f321e2d12304d6392a1dec3c50db20ef29e4d0e1278f0c8c7e247fd8fa61ff29e2c737278721b43b053c181060a7c0228096a77f03ac08e53bd86a20bf29ddc08d03ae4e9a9dcc1cd01a14ede106823ca76b083411d53b3818603142c44749817a1d24425882b0ae94af695e828aa763131c30653af81a6498a9d6c4a901794eae3a480bca63f019c98f4081804e007c04053a981ca12ec06853a781ca4e9625e80d0a7474a4c04d53a192fa0dbc4c8412580c602f40318124a73f10cc26c539d872e07a2092c25b0e8e0c7c09247ed817a1d1c42e87ed26c14e6e06880d701c206ca9ccc7e90e554e5e03180890e424d929cac45f09c54e4e97b81eea7230f3c225425584aa02f29c7c2d724794e360729388a7171fac3fcc86f0ff14e2604780d0a6ab018c9aa538780c602f43a1886d0e5601e40028240a70b1274203538180c64e029c1c0bd0e861d1c436885d0e561fb49c0c077000e10629bfc06f01a14df621c84d6a6ef07040429376a6f7031417d536f817a1d1c42e87ed26dd4de6191878ca6ef03bc9bac32324ed4dce22f84d8a6e30a2c008816aa51302f43a3885d0fda4a229b7c5e508414db601d809a8e9702f43a5882d109a19829b5c0c505f94da69598796a68312b49a05365894a018c1e79364a6cf018c9b2c43308354d6e9ad80bca6c7201426c536180c610cc20f535f812203429aec0d501a14d6e3a392b300f14d6606780c309cd4d5e15c9272a6ab001c03b474d8e9a02f29a9c79726a321749a7c759023d4d363758578a6970a4417d411f80c6047a9a4c0c305f54d1e1ca82f6a68b0da40f451c58b1a47129a1d2b310114d0613b84350e33018c38c533f8e8602f299ec29105dd0906120825290ab21d442a8682a677)) (q (ReplayFast.packedGroup 6 0x6dc0a18fb301de4e8c9419090a7470b3c1498205272f1d9c14353918e7649f4957538f863e0cd48d08fb2a54f4a9c14353778da21f741cd43dd87ba0f6c34c536d80ae0b0424a80aea6cf01d492291a0a69b056487053418dee0e4299fc03d01da06fc996c07526531cac985d271255d4b463dc87aca5971e0c3cb52b58292052c1e2529d830e4a72956c859106a1642950c6bb069d4a76076922e869b469c3c591df23410d161a2869106994a2e0a590e0824b01bc0925249838e4922943c1c324994a1616c93dea4eb020c9d1424180ce090212ac06704a91bc636286f0a3bb01c48ee526d81124d02930c4ad272d1c4e0348712a47b06e4936522f85b249d2142c087050948362549284a3cf0b4c994519f81124e428cec4b72699220616e937690fb12bc943487b8d8a4a8243cc083261521de362919c90eb06e49df487380e24ea208fc1b9023d21be0dc932c90db129c9b3486581064db242ec2d72539216e36492ac90af1b24965485180b608da427c6c5245d2136362920c80eb018c03a407b80c601ea03bc06300ed01f6031807c8a5f1b1c297452b8d8e14aa2e2c69d0b8905ae042816a84a3019c128409b8106026a143c087050d05b6042816c883b01a420e441b80d2106a04bc083012d111e0448446883301a420c442180d2108220fc069083d05be042816e84af019c12b425380ce094a090c0650241048e0328122823b019408e444581121112224c089089102660418098813b020c04e431b8d420c6a18cc6a106310c76350831c8a0b1a7c28245038d3e140a280c69f0a010c5e35083168517021c145444b8112112a376c6c50dd90d6636483588a631b1c298452d8d8e14b2425c6c7233d0d7e364835e86bb1b241ae435b8d920d6a361c69b0d8513fe34f84fe8ddf1b1437746f38d8a1bca144c0870511171e34e85c68b831a742e045c38d3a170a3dec8650f7920f6432883c908b21d442b47ff90ea1ffa3cfc8750f3d1db643a876c8e2f217438b478390ba1e0a3a9c85d0ea520de436933e8e2321b438847f790da21123efc86d0fed0b8e3ef82e28fbb1f7c3ee47c98fbe1f223dbc7df0f6d1dce3ef8772906b20dc41a4821906e208240bc837102d200e41b88028ee320dc3b843d590a20f52400c85110011fd642887f4907f214441f471f91021c7a3e9c7d3109d20be3e9882e901f1f4c407482d905a2132415c84b10551dee425877a8e2b21bc38a47e590de1f923c0c86f0f011b4643e86d090b321ec368485790e61b42429c8790da1210e43b86d08d07216c34147e190b21a0a3d1c8570d051c7e42986828c8f210c32343d58fc20f52171c7a305c5005e38f80168e371c6c00b47178e2e005a38ac715002d1c4638880168e87018c3a1437b86aa070416c837aa39b018c0db826b007a060c3a151a780ce4e3a8d0c0ef00ca49823b1c1b70ec545de35092d0a24f023c8f3479381be46ea3c2c0e3239d1176048845c8167022c05940af811602ba2eac6a30ba91d8603791a084b701bc12d425f80de097a12ec06f04b909860378260851f023c1474751811e469a214c071085102b604580ac8157022c05540b1811602c22e9c6a30ba5176e35185da8baf1a8c2eb45d98d4617620bcc08d02f105de046817682fb02340be42f180a24732131c0df250506ae037826280f30bc40d590eb224e01e48319019222236246c2916f1cae1cbc7b98139227d1cbe13581b704120214168806701da060c01e92a50e561cb4397886d10de217438887610f0a1e4c3a88779002e1d8c0b6928b247a0a1c08981eb0b3613cc1ab86af052e1554394516f828644fa03cc1351ee6406409e8e57224e444403c81c30a1e45da03cc03d04d603b4104808505a2019c289850f22de01e48bb47458c9e1b9a3a1d2b500e902f6148823680f312cc05e82410e861d14436886f0e561c5403c8413002d4f963cb885d0e5e4a923cdcdcb030e36d23b4c0871dae3d4c14a80ed030e0a2497a816a83570bc40d5900d21aa441c04281c106aa0b74104828b0f3620b43b49123027e41443b181391ec11d8e04280ed030605aa0d5c1ab05e21d8c80490cf1c6e07049f29049072e4f9c7ac813922194fa62d58036a7cf060c95a92a4a7cb04fc88647a78e1e1b9a3d0c72f10ba1ea417947958f661e2642887a08ec706ac178876327ca1e246f98ff927d23cb409c90128f13082404382d300da0d543c4828b0f2a21bc3d393e7027241641e29328a7cf0b4c9f353e585a6401482181c106aa0e5c9f28f53027243829f4c26b05a64a94397885d0f524ca23c4c2d3010e08241aa828b0f2a21bc3a2879710ba1e2439787170382019c07692750306381c135803d017a4a2c00b8079094617741e48413085241c29f3cdcb1e7e09ac99453e583064f8e3a381e88ec7021c16981ab05e21d8c104813f026a4f8c42e879705160d5480953e38e5e392c9ced2a51ed51d8e178813f21c106ae17881ab0286448a0d5c2f10ec64e749f141a983561b940d453e3828644329cec13d27394f869f0818503063a4a9f0cec3030e3cfa9efc08706aa0a2c3cd882d0e7e49d40018096a6e30b4c9b8539da73a4f6e0a19012a73b0824169939d24ea03b49ecc143026e3daa9cec143026e41640c18f6aa6e30e5c1765275810e07041aa93d902d51d8e0a190e08e8f021c3bd87771096) (q (ReplayFast.packedGroup 6 0x4a941ca941d0e553e267c4942d27e74fcc395542d80fa10cc2858f7ea85720dc3a6872b0fe650aa95cc0c3059e10f403e92b18e564ae439941a383463fe272ed4290412019c167808702b6022c03c8d4904d637cc73683c5036e397441b92d50eea4c6c0a982871b960bac9584d49a852056c03c83671a9237cca1681531e593526a1794290efa50c402a80571a9150c60a981e1041235246bc8291015602bc2b281ad0dc650126cbc1471e3536566ca8d970e5e3e1aa17c1a302b23fe2a16c209059e00f49528d4b0e561cb47ff925d2576490402b8251252e0a1c14586af0522216c18580ab06b606043e281110f7a03ac195542b80f6001c20c4d499a9635240c18f48a5ef4bdc95754298ed24012a13c83724a5508e41b9362a813128c27352a7830204623bec0790ed20f140a9877c9cbb128c25484a71cde398c0ee807101a11df672e80d31b96060c3be4e5d811606dc0f0820900ce0b3c043815b1a1234346e59409030603b46a092a706ae386402b94231cda50941438291015602bc2b2848d035a39741b1804b284e4b549488241247e1d4c38b82510b361abc9f25427a8120b3c1048dcb01da06dc0c18d41071a3974025808700ce342468692a706ae128ca138e6f0966398c03880d103b2378c1a68325285207ac3bc8753256e1c5c94b859b27c950a62b5931da55e4c740b654278e0239cc25a850b1cc550960db87970f324a6493e92670ef64c440b681eb03d215ac1ca8e6f071a1c0473984b5255e398c28e8de2a84707841678087256a0a1c14880ab015e117c2b292d7035a39bc1b1838d0dd21c0473984ab25aa5086416865ea56b1e6494c877b262207a425484ab25691df606181b728120e2c1ca877d03d1502e2548e730e0239baa04c31f066a0d346f1477d81860b3c3be877525731eac95c941ca56b39bc739839524c71c041c643c58ed2082416781a304d60f14a04826b04124ad416792631de23dac14a818700864bba931c2cf24c60a1c98d873f02aa502a931c29502aa36d21e2c26b078a4ebc70343c582b2035493183c49a7f009c11b41a38ed2082469f81a31d860a546bc541f80ea00ec778541d841249749f3c25126d30c7c1c541a39a7e068c3b48209059e4da40a58ef1052a00ec9f353699a7e068c3b4815904120b3c7788f6b052a4a949b48286a8371c041c9534f8dce193c11c4d3fa69e34fc0a990589a8305ac97a828a9a7f4d3c0d18d4b206e015c6a08d3f0ed2082403382cf010e01e479f80ed254a00f4395872d24ba4aec388924104a24a5c143828b0b360c7c357829106ae4f940c08161015620dc06180d90726506683d84ab09524204380907ca69f068c9a78768a82f4acc03d539d899246f29a7c14d02b24d3c91f873327394d3e0ac934f00ae352c06a8209059e094494b86af0412019c16780871aee35ec7b580ed254a00f4395872d0e224aec920859b050e0a2c1488357015606049f2c111282e044a9a7cd4b215a352c0a5813f1e924d3c7d44d4b859e0a4c9f54d498412019c167808727ca0a4c7a48d491a9603b4952803d0e561cb492e92bb0e22490412892970516166c08881130d5e0d5ca0bd17709de1c7c3d653e584120b3c9f5828727ca3d22a0ac701071d504e1e5841aa8231acc381538f8c9a0b120d1c76904120b3c0d1938f28133b0c7038295050e4c6c39f9409058f3b0c9f082c71e7d4e3e10482cf271e36d414a82870f2e4c6c93e873f281604d46f1940f837e503607792aea81736d43cd82c71b954e3e0a48155027a3bc414a8209059e4e3aa03c4c901a14e3e143879724fa4e3a163c043012d0b0e16386e30585068e0d194071c0e50260a79058a80f05240a58e4a83471da410481a31c0e034c6bc8293250640daa02c237042618ea953c209059e0a4c95341a3834605647255403a3be4abaa00c64b0dcd4fde3808390a68308246bcc2cf254d068e03c876927ee055414892c303f204f402680d5015e06840d181cf1f8a0d3418f8d790c961b9c9a08638a7ef1da410482cf050e1e5c93e81551ed603b409e894b1f894e3e7b58fc501da252e0df92ae8ed301e49a6904312961da47158271059e4e3a1d5c3ab06a54e3e87093f72802438404380ed028e3ecc9f990e1007a03b40db874f0eea044c08881e903d60e542aa8353063e4e3c3ab927724b61d8c0b6917709da15ac3d6881b0a555006870818327ed1da63b490e0a747025c00282868ed34e8c0a78768a7ff03bc0db873b0e7a49f43bd811d03d20c7c9fec39507151da61678ed7052a06149df81b7010e3d4c3b480ed0086025c39d87370e7a1d4c9e192bb0ef6044c088816d050e07ac276854f22ee00243d688372753206c2b5852aa747034c9d1494ba69a410c4a593a91c554fee9598074a7534ea487053f9836e060c01e8742a7534ea49fbc1531ea54fd62e88238a7e749c408f53f1887a10cc87f90f327df17449f6c3d708114fae102803f27cf0a1c9b48074a753018c0db8d5b1ab20b3c043818301da00f403a872b0e5a1cc439993c3106e49043bd87ab02da044c0f584ed0a9e15ac295881b10e20a5c177494ba69a410c0db82cf010e4ea476b8295030a43840a1814f1f663d4c0d480650086025c9d187370e7a037c41b877b21f6252c9efc4d303d54efe022820525df025c9778286a753410c06990e12747) (ReplayFast.packedGroup 6 0x62e32682ca80f3062c03c91229c3317742144d7b83d602646a5d2a30eed01e60c580792219342e1ee84088efb00ec0c287428ed3156c36841ed899607b23b3c3d50f451cbe2cf863a8b1f1d4c39d43c58b4a182a03cc18b20261da410482d100f20a54143931b0e7e1e643bd808700ce062c1e281b7030a07ac96a8d49013a128c22f84d11c96456406f84e080f3062c809818b1de20f143b4818b00f24ebc72581b70e5e163c1358fc503b21df406c91590ece01f4219851322a11df613580550412021c16880670efa456468580af091a451c02080750e56502441b4d0b84120a446bc477d80aa021c6bc8291015e117c96b850f22b5163e397805504d6352c856858f018603648ac92b922ba1d9c03a807d008210cc8a393ef22a11d9e16892b08b1f09ac08d872f00aa06dc3be8767052202bc24693530b1e451a3bec26b036e021c168806722b24d0414880af08be4d4c96b807d22b610cc28591508e5f35dc6bd872f1ed5062e03c818b1a16435480691071dce05648288f611c7e1df416b8209030a00ec72e81b706ce03b46a083571f1249c408f8e189f7b1cb439892a30ef602640f4855123693d860a78ee721aa0b5c8069051030a39747b0804321aa0b5c0db820901da35041ab83671f1249c40a192af1f79397614c93be9a9300ec9774d1d830e03b401d8209010a0b5c03380750e561cb492e92bb0e2249048d39297050e0a2c357859b05320d5c9f24d0b831601e43b482d11a1634748048eb304120a541438797256635246f9826b1b2f00ec03a4d4985a24024759820926a206240218d969a3b352468e8edd007606146af8d6304d606dc1b3874300ea1cac396873127864a8c920877b012e02640f582a30aae1b443e48e5d1eb204e47db80ef10de46440b54e5d81da1d8c0888d1f860a0d6268ec2d10412347401d8e5c9a3b347468f872f02a63a4a89ad3f300e944ae8bb91ff06b1445623780989a9335240ad8e36a14704e47494d49841206dc04282d100ce428c01c8d492256445414a818500860a1c3cc929926361dec988873f03d60274268814f23723e1a895cdb51bc6010c09c8dcaa22b050c74f4d4984120b44033815b01de02146da8295030a352414350a39cba056c6da4e5d830a365e14a92ee9a171da40c58d0b20123acc7fc8209052a05546f9826b1af1342e3b4818b078a3b7482481551c6e09ac685813f1f6d342e01d8d968ed340143b490ce831701e41b3808b02b6062c86a900d220e38fc033820905ae02140ac9051036e342c89a80d91cba099c13790a3226e44ac88a8fbd00da076409c8f6101da060c6a083571f1244be41b84a301a144ae02b8041225612342e88407006a08f288ac1b701de0d9c0a98f61030635041ab8fd5a6163e263a78775022207a4731c3170f5e1f5c1cc4e5d81b206dc04282d700ce022c72e80750e5620dc2518e631f7a39ce03681d901a1398e077932c9cbb036416b820900ce00e4020912b091a02bc148828710ba1e5c94c85dd25664c448df807d082a44ba685c1b71a1638660a38fbc9a170b5c10480ef1a16099c13790a3226e015c70c9331008244ac2e8823905224e5a70cc439086644ac9f7912e9a1703bc996803d0efb054c7b045cfa55e1d6c12b43aba55e477c38d42c1897613820d2c5d10c51062e0ad80790316433c6b090091c6e019c168826b0efa3d6402a81391f6e06fc077814b209221bc18f8d0b223203647318d952136386488e83ab058208e405585cf034a1b9a70cc1391f6e09ac994805500fa4cac21a9113267644526cad329266d342e09c8fb7201206fc02a80851a16129c25491150a16446a685c837247a1cac84d807500fa010421e8433222644749f791148efb402404282d100ce0d9c076803d0efa41240db8183254a1cac3968731278620dc920877b0ec605b4088811303d60c141ac84ed0a9e15ac3e388210a551df680480ed027e497c7db418b82b601e404382cf2852019c104818b01b21df4132826b1c3237cc02b83c51b2a398c72e8d0b050d397602b80d91cb9342e6f981391bc603bc02b8d0b0f2e49f48d0831f07560b0405581811a910b0616082bf0dcd398e06c81a7091e02b26cac2cf1be6372c0c180ed1c32015c06c80871b2a378c19a9425050e397614880af092250126cac2cf030606dc07680871a920a1c17592f703d135263cb942524fa0c7c8d0477d831603646a4476781b2082403382cf010e0a1c3cb9299256649f498880750946000c02084e3091a047c7ea458f808201d20d1c5dd0c4d062ea14820900ce056c03c8e5d018a03540c5826504d609b470c8df31cda381c73881b70b1e372c09c8de301de04e46f18057059e1d9c143829110a2068c01892a68b1f06dc0c180ed03470b3c04381a3050e0bac0f48775106e129c25584a91cc639cc73785ef03db1c0433641a38f2e4ad493e831f066a04746f1418b9cba0354a14820902b601e40d1877d1a6234d46f9902503163cb46a592b91af23ffc814829110a208e410985cf0c75062e0618209059e0d9c952872b0e62497495d941d0ef6094494b828705160e54357829706160d6c3e292ab0f7a21c4195858f031606e40f6477d9cba03540d1942900f21df40a98d949b2f4d4c03a4d95a39a36547c4811b1b2d3e2616780871e3603bc7c484a9250d473606182cf239a)))) (q (q (ReplayFast.packedGroup 6 0x4c4439f82c7012e02740f58043008e13447bc92291f0d04de0b78759026e3bc419ac1d9074e0cd41c5413783b201ac16b8209010e019c045814301a2128c82c81b7026e4b549d5818126361dec0f49325050d1d6616b820900ce1d9474f8ef1074e0bdc14882870f2e49f48d0831f0eb24ae478647658e8e4c5c3cd8fc5011601ac16b820900ce1d940ee915b0eb234269a582868ecb0b5c043806701a2128c948927d23420c7c3b290588f374c5c3a382d70412356c14882870f2e49f4a068fc48ecb0344928838a8eb303bc9244747836e06fc7cf416f827a05ba1bec2d70412021c0339291256e4f9a0b7c16f02aa3f120b7c1cf075a0b5c104838b063e46843ab82f7253205261488286826f01ac043808b2586034414884a3257d03ce6ac82d70412021c033807901e6037406b80e101ca37cc72b8e071b6a3b5c7368355030a1d1c6a0828b24be07ac00192990e6e4c44268809881e7356407990191be60df40a48eb3260e3fe40dd8d351a620b5c104808700ce0c8c09b8f2d0086062443a80eb0eae1d748ef871b2546490494c923f27564e8c04c811304ae0a742ad83f109de166c20b83d510a505261be93071ff205249418ffe82930c8c0b7818102920b5c104806710ea012407587570eba490494c923f02220a1c11491a682df0b5c10492c305220a1c3cb927d02de0df69ed8f9682df019c191887502933cb409bc14f202503ce6ac82d70412021c033807906fa052476b81370eb234246868e571c0e0d54917928524be1d1c145800301e60a7439b81eb0f324a6404c855724ce4c4443893a902dd1d66172875922de0b5c72e8ed704123f3c0778d4106ae4b647e780ef20c63b5c7b980431fa91d66104929d263e410a09bc09305ae08240c293e11c0e418c1aa828b0f2e49f493981371f3d052610487590292395c94e931f200905263b28209253a4c7c0a4475981260b5c10481870eb2395c3cd835505161e5c93e9273026a378a3acc76505ae08241aa828b0f2e49f49398149827a052478d437d9ab20b5c104808700ce0df43ac8ed71ea6395c6da8e0706aa4c7c04587470516378c0f58799253201b4933931102de128c2b58e6f03b603427a9cd5904123d4c6ac8079212245bc84892d921223f3c16b8209227e3b5c0269235050e0a4496180af0aca06b4867c3b305fd4246104922f263e03b4821d3d91e36053c7e2475986fa356410487591cae48bc98f80ed200b378c09a8dca8eb30df46ac82090eb23d4e77b922f263e03b474f81371d251d661be8d5902aa40140cf913f041248bc0768f6a86fb01e46ac82d70412410c7a982d704121d6476b818105ae0824043806725860a44143929926220bf410482d703024b0c14882870f321f3c15e8ed7072a0df4831818325b50df625182d706aa0df43748f899f1218e2821c1811ab20b5c104808700ce401472b8db506aa0704045828b0f2e4a6493e931124e6128c6f1806d277140166ac82d70412401477b835505161e5c93e9273027a3a7a802c2d704124b0c14882870f2e49f409e8155227e49cc7e24fb3838206fc7e74f539cae381c1aa81830516372c3cb927d24e6378c09c8e4a8eb31d6477b4ed7838206dc8314759a7c20d5409b828b0eb23a7a6adc181258602ac70380550306372a6acc0791ab240146ad90cf220e38ac7d98ed700763d4c9459329208606dc998909105b6440417e80c501ca43ec877807710f21cac3968731053a0a049e192a30ef605ac0b7809903d603cc2a8858d235543be21e8439086643fc87790f307ae43f62f78428a12301e480290cf220e38ac7d98ed71ea64ca48219331036e4a2c01d8063010a397484892870186039487d90fd00ee1cac3968731106e4a8c3bd809909a207aa87ec03b00c610f421c843321fe43bc879805f0ba20f5c87e84070e6e117c04c528780f24a1c7a95331874e4382996c0e509c54ca603c930b1ea543f60428837095612a4880941521f94c2e1d692f0a1d70b6c9484f53a20e38ac7d98ed70076433c802807921d60b641aa93291cba497c84887370e56025c04c807705224cb47a9933121f64c2c0729043268e3b9a985d1071c56433c87582d91f663b5c9948e5d212200ec802925f0e5601dc39b8099012e0a449968f53266243ec22f81c100c6021403c80e12676128c17b93ab0f9e4c2a99dc0e109c54cc602d843927e243ba996d25f0e9e03b494e811304020fcc11b805f21dd4ca68028fb31dae4a2e0c2818720864a2c7a9530b872a0edc1bd813527914b2e38687049f6701e406b8fb3250f4c5c8704fb39f66433c80290eb250e4014867934d208643ac16c8fb3220e38ac1aa8ee7072a06dc3a381eb24be1cac03c80d7010a01dc96592eb21214b2e031820505164a6498884a309a64b2a977c3ad05f93ece03c80d721c24c5c03c80d7030240149a6904303063d4c02a80ab0522441c71592e921224384867820521d60b64142879724fa4bbc0778fb2a5df047c7d9c1391f654b2e27390faa57307741c552b58a9a018c41b93eb0ad60a6c8d552b1a4be1cac03a928780060014917525f86aa0b649e192bb226e004414551cd875a4bb289bc355038205aa891c2bb1f11441e0ad90e0a1ab0aec31d82130b3e08f2828c1dd274d40361028287259608c27c4c66d1ec3169431d4ee7836e4f8a71fc3cb0831) (q (ReplayFast.packedGroup 6 0x3cb409c8f9682c3409421c81a52039050e7fc814904ce3ffc759803b05ae08240a180770e561cc495d877b050e0a44932818103123cb402d8851006204620a1d01302a63fe4759803b05ae082404380671e5a06246a4829124ca1ddc3ba92a3106e0264251845f099e138c8124137a032404c759803b05ae082407083b70296050c03b872b257604da0a1d0131d6600ec796814305ae08240438067064603ac08e87570eba477c38a923f27560f2420882570946386481041499d6600ec16b82090ece4de403a828b1f2e1cac92e91a706d2404c09f8ff90e8606240b040b1a032035c05881bb1ff205241338fff2642404a0a4c1bb1ff20524395933700ea3ffc01e92e9033e3cb20a4c2d70412497495d91a706e20a2a058c0d71a6640640a48ff90162099c7ff8165202502c680982d726f23e5c10480b105fe1cac398925d25761dec8d3934505150bfe03a803d02c304e479640b181ae34cc16b808700ce06049748fff27d64cdc148872b016220dc0b083f1204a124424782ff07670ecc37343f1894e12a4810851d204d052680980d70292099c9908ffe8293406416b9379028704fc7cb40f3813a356403c80f301ae038407281431dee418c8ba8185034e45ac10482d71a920a4472e90b7029209bc9fa9178834f00ec21c846f02df01dc9848098829344fc6c48d851a3a054c7b941439dae0b5c104808700ce0d5414587970f324a64959927d24ce1dec9889273026a44dc00180ed00ee050c0a4813920b24f7c8ac41499f3e4f7c7f141439e7e4f7c7c34135a7c205bc74f81851f3d03ce07981c11dae3ecc09f913e81e702746ac80f304de099c16b8209010e019c03c8143026a42dc8bc913f1dee00ec0a49063030a352414882390ba245ac93287790eee1dd495992a3106e01dc04c84a30872117c6864149876e069c0c393231a9104d603c8d59013a03cc133814305ae0824043806706aa0a2c3cb879925324c6c959927d24ce1dec988873f24e6128c09a814907e205bc89b800300ee04e47789059013207ac22f84d509c245620b7c13902de3bc21f8c4a31d3e3e7c01d818503d601dc04c84d308be13847f14149a7c244dc00180ed00ee3a4c79f809903d6117c26a84e11f0d04d66ac82d704120d54145879724fa49cc03c809d01e6099c0a18149026a0f560a58fc482930f5409f81491de10f5674f929d1e35050e0a18d87216e44fc0b2d2e90572015c057856502c2433c9a7416187720bfa0a1c2d70412021c033835505161e5c3cc9299256649f4933877b262249cc0a1816102ca44dc00180ed00ee0f541f8839525d6128c81b81eb09a6139c86243f186aa3b9c09c905887ab3cfc7a481e905724d1a0b2c18125d242b481b818302723d220b0c06d0946022c9dc414386aa3ea497482b903024f749328f9e81e702746ac82d70412021c033807901e6046c20b81c11dae36146c481431dee00ec03a872b0e5a497495d92a32482469c94b828b050e1abc1ab816102ca0a6409a80990e2242dc7b9845f0792166c08984ef07e21e8c8b583d500be102c2f185d122f1050e0e08d891b0a3b5c16b8209010e019c0a192c91ee603b401e80750e561cb492e92bb0e2249048d392970516166c357835702c2044c27786830e4e0caa20bc0791ab2027407982d70412021c03387650ece0a2c364835506ae361477b803b00ea1cac396873124ba20dc95192410ef6469c94b84a30d5e105c7b9813520c6061404c81eb08be1344686c4e522e9105e9e184168ecf0b5c04380670f2e4a6495992b7262201d403e92970946010401d84150bba3bec8de8f028ecb01e46ac809d01e61d9489f876505ae050c3b390631b1236143cd81391ee53426325863a8f370b5c104808700ce03b401e818300ea3504395872d0e620d5c9e1925d0e2249043bd816d234e4a5c2cd81eb09e61abc95a93e48ecf022c03682d7010e019c0e692c91ee600f403a912f0e551d9616b8209010e019c1aa92b1051606043cb929925d24acc95b9311266e01d403e92970946010420a85dd217646f485e441781da061c388816d0132044c2cd841709e60fc43b34149a53a3daa079c2d7041203cc7e7835525620a2c0c0879725664cdc03a8fa900760522079cfb305ae0824172878d064636146c4876520c603cc77b803b030a01d46a4929f053a3ef2079c2d71f661e3419180ef1b2a42dc07992ea8ecb0b5c7d9878d064644fc0778d95216e36246c280f325d63bdc68e81a782963dca079c39505ae08240798fcf06aa4ac499a828b03024f1c3cb83b725663e7c99b877d1f5205269748e9e81e70e5416b878d064644fc1db83b90766418c9fc8f730efa3bdc079814385220ae49f590b681e7361c02a80ab015e06040d387430dce010424a916a813b356403c80f3013a37cc06e82fd074e404a04ec09d0186037407080e51c0e39b40a481b705ae021c033814307160e3c18f91a123be4eac255940a82870e9c725409d813a050a0a4cde3066a392a0a1d3171c9504de0a482f6813b04dc977809d02861d943cd81b720b11e6e16b8e5d041242b402890590f361dd40f4839521aa0bda3cdd2bb1a111d960a1816e813b4bbc16b820900ce1d1c04e816f1cba0bc48564759a4e2494a163c59f0ba505be0c29058813b024c04383a7029e0bdc9f08291050e1e6494c931b0ef6) (ReplayFast.packedGroup 6 0xe6a72ec1530359395e368866f0d8138de438830525560d7a70cc57d0e0d37ce182835e9b6b4b8c3604d95810a020c6c4c1e7031d361e40f8d8590c61b026bbc4ed0a61358e359870a9ac3019c3f8928f247e4a4400682529abf022425888369ab7022c9ae4d59803a08da6a5c56523e20d8c068808b035d352637186e5092d35062b085469a6b07a46a580969a6701640564d3180b608f268ed2a30fd534361e7843510fb106c3d1d39900f51e6e16a82e11dc11e560e880e327491df6032887d23c204723bbc04300ca1d9443a8767a4e21cda3b2c189012d1d1e351823c8e7f010413b843b00f51cbe2d286348d0711a402392748b370104217841b09a34e6403b44cf809a02b2239c57b082f13d42a0441183a603ec0bb43f18ca6127a1eac0971a9607aa1dac0dd06e3014c8e5434d838a0c8c08e4335808e11bc04d42ff8c921cba0cfc17702f6040c2a041658b5a4fa20a5c3e307c21a620a4c08705b20d5495e4135874e050a079c3dd080902c61dd83b50dcd027625d842880f3356403c809d016203cc09a910c826f13b42954135a0120e9c0a4826704de426c88e92ed02863b7488c81351eb2016c0a581a72226174411e8035081104d609a814904ce426c137911d074e4bb476e8143223240240c381a7222617440768137010a019c0df91a1063e091c0b29049033e0a4411c4165839e0e2a0a4c3a706ce40246af8d6305ca05247ac81391f6e06fc07781651dba00ec03a93670e561cb418f93c32546052c04b809902da19147de838b039e41220b2cf5902723edc07781bf074e4bb46ca909a8293402499f8135866a3eda079c09d221a027480491110382356416e80b1010a3584033807901e6099c137909b223a04d476e81490296059493981391f6d059601d875723be4a8c39893ab013201dc251845f099e4cb488c414b830a052c82441499ac2426c09a8edd2012070416e808500ce3d640768187026e49cc7db814901c203948249119033e05940f5858d0a1e446a0cfc03b10f2025c1a69292829340246b0909b026a3b747ac8187010a04fc8248149052249940b2c18701da00ec04287790eee1dd495987532546496c41b80770222044c04c816b02da0d348bb854f0c8a0fcc23988030f69052601d8879012e1cdc41b84a3069a139c88c413780761d5c8ef92a324821cc404b8099022601dc14883f304721744889413581ae0592079d0092222070416e93791f6e04dc76e803b00ea1cb4951819f012e0264322813500ea1cb4920872b27860b740e093791f6e0b940768149022205ac1b4816101e5067e0c38134826f444416e900903824de47db81370269058610193372486094209bc2dd03824de47db813701da00f403a872b278649740b5814906d20944100820326ae426a0a4c13f27f2412209bc13f2092060c09ac1391eb103ce8bb8795055102c604e8e3702b6443204ecd5900f2082416b809d016203cc09a8eb3007604dc133826f1ffe40a480983a70286058403b872b25760bfa0a1c0e505f904de01d80750e56404c10482d725760a1c14883a7249e507209ac0f3026a099c7ff9013074e4bb209ac0f32026035c1d392ed1ffe0b5c99193ea81e704dc0db80f326164162079c137036e06fc079826702860b5c10483a702923b0c09a83f082930e9c09b81b7037e03cc133814301c20bdc148833504120b5c74f83d51a92061c78d4143828642b48e6905881e704dc0e181b7036a0b5c07981490e8e3b0c83e803b00ea1cac92e91a7252e0c7c1c987012102179428e9070829303cc0cf8137036a0b5c1d6814881e7067c09b837101e6035c04581c3036e02e40da82d70e8e41f40368e7323a64144263908120f641c42f284330e264a5a1b8c1b7036a0b5c99b872b283a0eb482c419f826e06fc0db81b505ae0e9ca0e872b266e01d401d803d0286428c74f4143874e4bb47d4813f206d04de16b8209010e019c09b814304ce09bc0cf8ef1215a457401d8371018a0384072905922b206140d38d49228e0a4402f85d1047600d4208929508be101a208c4ab094e457c87e915086e30bf41d69059030a4d2c6a4419f833e0e9c04392d526360bfe1b88286833f4c5c07280c5074e067c17f818507e335241b8c29105f10d3626984cf1af50bfe07280e1018a41fc83d94190956129c84090710bde19b20cfcecf1e160be425584a91e1e3c343809122828704dc0cf8142853b12a441b414384120b5c3b3828702860a2c1b386c9283e1cc43bd872d25460b94778905900761df414e818503d602642ab8d772369067e09b814305ae0eb40e78149a83a1caca0f414384120b5c3b3828705220e9c19a82f7018650741c5872b063e01d41a6803b1d3d04de09b81430e621dec0a4826725fa0e541d390ad20b24c34974414985ae050c395820925760a1c148828b0d921cc43bd814920b2067c7b58d770f35067e06b805501560604932414982861cac16b820925760a1c14880d7074e0bda0a1c0d7266e4bf41d392e5215904de1d692fc81e7473485640b181e6406405881bb038a3fe47cb813f202502c604e80f300f235640588eb30076406416b8209010e019c0a4826704de3ffc8149013026e3fe40a180c501ca40940b080770e561cc495d87cb106e1dec14384ab094e0a4481590210bde19b417c86e9072a07a41bf81890646))) (q (ReplayFast.packedGroup 6 0xa44048801b011e0d5c46088d71e2d0d5e46d8091011e0d5c17f88b31c6221848ca88b7114138c63d7831711d523e613382651c61235e17f823a916f1b2434d88b711f2494446b855904523b2e8eb91769d7f49ec48a4913922622b275ccfa512262282755c8610f5e45da472c29f05f6401a460c08b011a0a641498eaa916722cc114822f118122ce459822b11c924560478ebf122a06140c38f34922b3afc045808f1d0e060c75c49138116023c7658185205d23762aa869b10b2210c40b8ee09133024404786431131236e1b180c9018e008c045808d03f206a40d78d4b020e152c2b188d925a61ed43db881711b6244c82a891491b71b2434d91f691b31b2434d88d911b623743228f029f4b42647d28323211147de32286d0a1ab140427688f4a0ab13b4280500f8a023ff618c8f938f6e206278bc08b011e02347528ffb052a3ff274ec01b005a08da485c90b06463c5c7c981891d3901e603c893e9fe31c343834f8985fa0b0a792c5e70d31242e045808d1fde3c8c0c48ea6919b0d84045801b011e00b48f285158e8e0b2a03cc9050a2a01e44668f2511fa0da44854f2586ce02fc17d8f249ecb214c41f85c09e4b1b9436b93cd027e0f0a75fc08b011e02347548ff103123c92757c2c9017e0bf2686c4ad1a19233628a88cd122f023c04882fe91db167434c48cd8dc2023c04586e50596228e00d802d047901e6925807911590cae195928b0d79226617f891680f3031c4828515113223341c98079246a23b42a5811b0d361b2442286d10f761f241ad8163114623d2476c091011a234627a857d0a9114a6364884480f3145444c8905119a23f437286e102360244045808f011a23b4164863b0b4a18e4349859703da1524016825b0122023404780790d560c2c34d86c9114623ac3dd87af0f86215418b835b06b214a414d88d091db145437286e1017e0244045801b011e0bec86a82ca919b233437286d725bd2336491813f011602347b248a38d560caa44cc51524962414063838b11322284476854b0d361b24045808d114621143eb839b03c2248c09c9055201d228e37286e10116023c92888cd05920b2c172822107321f5c3d7917711ad226628a854b0dca1b8434d924b120a1b2408d808b011e0c2c3558eaf11460cac3dd87bd0f8621143ec919107320b9414b82c911313abe063838b249602fc04581ff124604e482a808d201d248e045808d11633afc75745159246051c0a0813b2496241428a92951141145648285151246051c0a0813b2496046c94a91f68a2b143c28a924b120a046c7c4923524ca228479c836706e61c1c4585265920a04ec0a3892302824a5291ac30b060a235a7c4c70d011e024436a80c91f11248e93289229e731aac9494ebfa46a3ce40c38ebea3ef1aac185869b0d92024404788a7114613b42a7836906561eec42a88450b2e18fc31d4ff5a3ee2212757ceaf1fe94a7e945832a9e531edc794529d879e416294ac163011602347f98ead03123c9a949c32b0d824a2e393886aa4a30244047864324a14a1e273849ca50b0c148fe527b8056006c08c52738ada14b2932c091011a4f5292fc03b00ee494e9848864a4a30bfc47d524f83f20f02925c08b011a04ec0a081a89e0713b47818842a4933e7c27f52438d361af4430883b108a19dc2e14f2990d61af2757cf2903123aba91ac183030a3a327b2d00f1dd6061c7b250559dd6061482a522f842a09728e6d32b234f491408e517980b202ba523ca5d149e0fd452351758da645be10d821d0d3145ae04382cf25a9457e106825ca2b712b41e784212716112a89fc06704061c4289bc0e1076e0bda897c5e5083d448e04484af106d447613b90e6a2370b740e49290a23307540bb511381c244460e780d0a21b0384883c1d101a1440615690ff841e0a3a87ec1cf075a0e2a87dc6150c2231b243fc87f10bd43ce35586bca1df11942308e8e89a3134420c50cf8c7a192c22e50c589921c0a85dc0e301aa3a5285bc4a708660cb63d1841e864f0c9c33a832c87c7142c1f187030bf210a2856c03b08ca0262851d34309b1426e41a8858a123129482850818c9618da83fd1b71d2541f607580ef1cfd418e0809220a0b31c54396505180ca492a824c05f2087174411e503780be00da815c2f506c2194c05182c8a0530b3c1028293050d409e25a85df08351ce639c809aa04b0314040825c881b1304206501d837249ec091501983aa0e2a419c5550b2220c4419881110c61414280842d0ce61af2809d1f30fb140261b991952336480a802c565015206ca7ffcb631ff3287c30d8b5a9fab16642e14fcf906a221a7e2c81311093ef61f584fe881b0f7c2144403880600842064fb780b212147d9c3d908093ea618187b7062d3e7e40b88589f2f15b42a685929ef3204441d85c10cfa13fa7a9c5610d4e167c22a85411ea618d27b9c12d1ed71aec28f4f598d760d227a9c6550ad21bb27a4c30306de0caa79fc6bb025a0d22796c5690a853c6e2cf86349e1f158422a85409e1b168c01b4f0b8ada14ba781c8130a013bee35386c09def21843604ee7906220cc4088ee190c6140433986c09daf3b5c18c4edd8b46168401b4d958ab2365276bc6750d813b3e28084ff020e0fac0d984a103c213342ca4ec389ea150a6bbc54f1aed3ace973839a9d3f04340c84e6f86ce) (q (ReplayFast.packedGroup 6 0x3edc49080892179395619783a706a537de03880610e561cb49388781255e048c0058003002203ac41b8f47048e08c2446c0c100e237dc3959337206a3d1c95290a105ee0d441d3888d216937de0388061004e49c4957800b01d620dc16b828f1ead379e0ac8071004a009c05b81b9206a41d4133850d0a0e058434c8dcf863e0c4a4a0c6a70dd924ee22a863492430c8c16e901c923b13bc03580711cce224c269815302b23724702806b00e201b46f081b901d601bc71480cb20a20b7c16e82d11cd6395471e8701074e0e3a278c65301521282277c4d3086210cc215893b0d86218442f88691022466441a8dcf123a155427f85930ce613c427784ed124237dc449806f00da01ac0308de71bae15f44a092030dda06ec16e936e8e431c842104df783724abc3af87f30347068c2104dcf927610c43618861102210cc0358e510856134c26a891d0aaa13fc6e784ed1241373e218843300d6054c6e78de9231637dc0ac8e0c9bef06e429080eb1e2e4abc6fb87570a7a1fe49a88e70a6a70db490a5351879e1112926c1bf24994d3e065802524412236030832305ba223480e534d90c24d1e3d78316a68b08b48bb48ad915a1b0a6ddcda51b7a36840c28dba9b4b36946d381871bd536960c481831b49163e04c858f02254d0e03580830112223c6d784851c954d06038806b1c9210c4728487d802a001443e4de980e201b40358de908623782706c07100d638342188e04a67f010403b83fb0fca1cb246ac64311a9371e0388dc7086610e47bb4dc780e201ac6e4842b1b8d4cee2a686f0a66b10cc21c9144a6631cac3f48418a65b19448f2518b80e201ac996918b087a399a996c433086239ea86bc6510dcd434e99b872b049e20da731c3031cc5166e1e5859aa11f01c4037806b1c52423c13890d2a12701bc0358e2d212609c486b532991820c5a990d33305dd4c761ca92eaa61b0e64985c7dd1111390e1328e42a00b0d9480253078f5e0c62977c0eb20a14bb62b28404a5d7030417e52e98ac61b9a972cf9325a5386e037806b25ca4ba4849826f1c354ba6037806b04d209d471652e580de01ac73b910304ce432296fc26b04ce427a96dc01508414b662ce860aa59301c40358e4904d6448295ec019004e08f295ac0cd0182139a28ac6df0a294ac600f825aa52b1cc43f7843327014a4e9228122a4f70b4412047138e26094a905c1bf0382482a932c1c3030e149c88a93c5213149462b181b2a497080c91ac2df04a547de26b94171011476e8ed8428a3af132421451378b4a18f2893c5f722bd435633385a50c0d432e242909b87b211720ffc0e1075a07fa84cc0ed030e05b284bc6b50e09422616a92908a7714ec910502fa43e096a807c065038e4b52803c0d5032e02aa7fdc4f707ce1a627f8c0c1017e0f6402e80369f4b14f48e14f3785ae095a79ac1c502393c9e2b0844d08e53c5e0df80ef03064c723cec2870f3a1f4c32e4897912e1972781ceb30d853b8607a92209db701bc12e802d01a13b2e430883b0b813afe35887029d731aec34c4e1f8c82387a754c6730cea403a719c6b5070a3fc2718c4f50a82103428f4e1f87ea18642e04e1187ee3de26fed12705fd36ae22a849e927317542e9805f1f6524ae36b86d5089e1272491c54d0ada14aa48ac3650ca602a4164490b86de0e6a482c059016523f6048808f1ec123d63508eca91e7388c86e842f21bd23c6048808f11e20bfc31148f191de00b412d807911fa232449c824b21cd23be49f88c90c3e244246cd10f1dea0a548924023920a008c49f48d58456171a453c091011a158c2a248a1a136164a011c02312551f863f08899902e13fa011c8d511de01e445080231131227e2b2849c913301e445086ab0d361b24045808f114e155444f86c110c21ebc4229177054a0a6c76d402386161a6c36480c9018e008c045808d06c607e40d781a91a96152c2b1810711b20c643db86d10c8a2262450c69b0d924944450836311e6155442c8817106a1554045808d11e207840d781a90ac62452478c5550122022c2ca85930ad2248c2b2856311e223d4276890b09fd248e2aa8091011602340d88545122b041c86a48ef8ab2235434d86c9122e23bc35586c110c22114321893491f7195437748ef8ab21a6c92888fb108a2184361861911dd244e79b8f27030a3a2a485c46f08c23bc2456c8610f5e4b4a0aad2f703dd01e603c893f02aa241445688d491b722cc18c48ad915a236a47cc08b0036023c016823d059522b6016825b06c2022c04788fd0d5622b432882cb044223ac472d17711671edc43586c0915b0e9c1db88ad06c2022c047802d1a62062a456c08b011a06a4456891512460d5445948db86c2235e045808f05920b0c32888a2918320fc3d948b786060c620aac1551209225e41692d486af3cc40c28e8282ab24fc03c88db06ae055444b81591d7d05560168291003608dc0aa802d04b60a44047808d1ff6422446088b7212d2306046808f1ff600b412d83a7226e3ae20aac02d04b60a4405f808f045223040aa88d71c3e09c417d90ca91af022c047826711f237646d583a7226e38cc6fe8323030a22820aac155029e245444f48c1852202fc045808f011a239475448b784d638440aa891290ef1a6c1b9887686af0a4405f82fb06ad22ce045808d1216248a1abc93f005a) (ReplayFast.packedGroup 6 0x3d8c0448061252d091e83492b508be10547b188bd048e0ee697583b387720eca123c06f1eaa01b478e845f0196018401285650ac205640bc8f41048e3cba20ac03b00de3d540308019004e09ac168841524ea3d2c14885d10475340e06680c11d99247e0358fa6864b20cc44684b3064201ac21983250b1a340a192c06b123e0c940368db9038e117c030871c9a0705646de471d8e3a136a48fc083011236842428dca911b0c844198071256a22347c0891f0b1a056479e491f80e201ac6e4843d1f06340c0368f19038e12a40378f5100c2370c48f9291256618a42e88e009b8701c40358dc9087a3e0c68184a900da3c640378f51005200646e18f3d1bde101c2e888911e8e099c91e4def80e201b478c806b1b92340c0e3806f1ea2018422f8def1d2212147bf91230e563954700d3371e8d37be038806d1e32340c0e3806101064b5a6e1c52100e2340c0368f19038e12a40308749018201c400c8083011202147488f7f1e56065c24280ac9a0701bc0388f5105a20b747af8f7119ff0e9c975491f819a01c404180891d22432c7bf488d82a60c82392c7250d850c8695a806b106601bc03680611f9a12cc1908f6d1c9a3f1c8718435038e458c72a814d215e416c01f826700ea1cac3f492710246047c005801321a61082190c8331f9a247c03584330862370c0a68e010b1a01ac0a68e0100da37740e380290032101422f93431a0633fc0378e2309663c1c834806122a21b9c4468def124224b40778321255e213c3af882f0aed4546035806d1bba340c67f806f1c46018449683211242394c4278e450dee24ba7e6c83300e23da48a9814d20ae163403580711c923f3482b491f906601c40148019080a122c2b08481269e4de49b78f6922a645448088527029a247c2c69056a6f301ac0148019080a15849a78481091639346e18e4b1bde149c0a6891f0b1a38029b7c029003210142b2848b004a10cc08c8f6ca6bb1a5c9abc6910a3d4b2639284fe848f03bc12352bd8d7a484c18c529784d60b448c5c83720a21cac0018074a2c30824120510b85ae4a5a0b0c26702c143de172826b211d430e43f92dc9be305dc6f850c1853e46a220ac2d104060a7c93a809b082a1cec85ed2b704a542e6132927aa1573ca445b50758cca1c12834c02900321a8c2044ff781820bea7eec54f20a93f3600c807100de01b40128433087a3f0c8ab90df0372395485593370e621dec95381ea916722cc9694f0780520064204864f08093716833843320d1234e1b288d2906720cc4944dc18cea0c626dfc8610f5e22da38fc32322e10f4e13588be848f061412343d1a7e64cda192c06b00de36fc06082dd05a2371498b8dc08643179416f9291251e108400983d307a249dc19283210d7a1c7c42f483380d607fc4198f071f4f4ad46e64f8b8fde4a3c8ef929100164aba72fc42d1cbd3c1e41980cd0182139c7834f578b3a1752721ce431c5d3c1e03581ff02a6393277cc6290c4e16742ec48bd818218a432882fa906722f40a988329cd70b749bc483383fe033406088331cd610d4766c4e71f153ac63d7831c9cd707fc06680c100e239aa419c1ff019a030403888331cd7139c7c0483383fe10bc95a8f7b00de3d5472a8f4b04ce20ca45ec1ff019a030445e84e71ed922f60a688bc9297252c21d842f22ad252e8a284352299232e8a9842f229122f60ff806f00da00a40128019004e39ac2178435256a35f48b090e31f8e416c8a491630a1a141c0dc84091caa1724857894b0d3120ce4658833117939ae06680c100e2373e2739152911b009400c819b023107fe038806f00da01ac01480250032009c277888d1aea392486f8fc322aa10f499a915703fe3da40a684090a1a141c82b85c90ba206e434c90ab12974cdc39592711b9e048a0ffc88d00e213bc0358e49266a10f40368fc300de437c26984d50196041c0758e6b0e561cb4399927125461eac1a6913d1d623bbc766815d03fe065c4a590109d9b01b40388fc300d6041c03790df0182018400c912125920b441778291015e02ac2429151011220dc0df815d032e4042758c06b00e2392401e80cb004e0264432818103120a4482b828f03fe442c14a91209cd701ac0388e4922ae01bc86f8e67a66e42ac72ac5d1257937de2e882b90475091e041803b01321cec39b92b324fa20dc03a82470239163e0c4858e9bcf379c7fb81871d81379e0c481831d612476938811c911b247421c84ef09a61354038806f00da00a400c802702a622342048dc71fa643b40ac80eb20ce047c3ab91df25461cc499b92a5217244a46f3823a911b223421c807100de01b400c80271b8e3f4c876815901d6419c08f875723be4a8c3989337254a42e489482371bcf0a4415c88651df1223621e807100de01b400c8027111a43e47ef8f8302b203ac83b811f0eae477c9518731266e4a948619133046e0a4415c88651e0d223635180c100e201bc03685c90ba205644468fb121ee41047a8850d0a0e00f40758699023e477c3988075211e4ef40128027062522360ac85d10b921a8c038806d004a009c4468f9d1fba3e9c286850704ce4cdc34c872b1bce3f3419783129bcf01840dd82dd111620da446c1590d4616bc03880611bce22341488df7266e430481a8f470a1a141c07592a50d32047c85087572546219472a8ecd216a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac08992b51c9a10ac723934308be1e02465c06b00da37740378e2300520064168905126861bfe22f840489df07fc0358113256a3934218806f1c4601c40368e4f09de24b446588f7068a0d9c861892f0e021bfc729834b0bca1a543068926919724b40358e4f00da37740378e2300e20c8c4658e44920f07fc0358113256a3934218824700da3774075806f1c4601c41a68e45073a393c277892d1197430c49787010dfe394c2f289270b4a183245fc1b92722380a38fc0cd01824cba249c0290032124c20241ff822610d4219807100de07fc95a88cb21c6458c99b871e917311ec27041ff822610d421980cd018201c439587df03fe252c8b184e108be11ec8ae84ad111f0f3c22341ff8e5a07fc95a888f048e044c21992a3007a00a400c84050196009422f84851de602640c0818702ee4052447c247022610cc0368fc701d601bc871872b007a456404483cf227e1c7e72a90ae89a706e41e9c0eb255d0e760e392ae83ff044c2178433256a4522089c0cd018201c4269871f02264cd46e7411389a601c438f80cd0182044c8ab843d1b9d044e38f824700da01c47e180eb022645540e392af09a61c7c038806f21be477c3988e6682271c7c038811300da3f0c95a91530c1e01bc86f856903fe24b41e9839d06ce0c8c1a288f6873b01c489081e1227a0eb4483839d25ce1b0a1e9c4d300e21c7c95a91530ad207fc03783d321bd1e06014801908091d0e14f80968e3f056408943ed87da10e421d918687db45ec21e917c857b10ec6c6411389a6091c038806f0e3e415c8208113209e0fb47fb82bd057240d413380c100e2033445c84e1117e135483942bd9fee0af40388d3d0772123c249874287db01c40368f9d01d601bc820803d00c200a400c8ec1010637843c0873b012e0264148845f1a7e40d499b82030e5a1c541f6840520cd1e06038806d1f3a03ac0379041007a4acc93e8075266e0d34137903520c241dc72a81350e87419c21c90728227091c038871f09a6032c0128113030236cc12384d30e3e01c4089818100de410495287330f560b4413580c100324cf4055411380e201b47ce80eb00de4104952872b0e5a1e0492092a3007a0184089874320e634bc83383f307de02646f88ec1208e4c5481a913f0112223c23f90709a5f01c40148019080a117c24680991d811d0e0378071208209ac0148019004e133421c843d1b8a41dc72a8409206a16bc101823105220a4c14790468e3f091c269807100de01b495a8d2f0e3e1d0c05c81b91f623f6c7dd84391af64a947e98735101e00a400c840508be136a3a1c4d3048e01c4037806d0e8643d47ed91311a5703ac797474389a6091c01e807100de10e421e8d7b03d61de495980751c0a1d0c95290ed1caa43e23a1c07122523954899471f9d9a1c7c6bd84d3087a10e47a58d2f048e018469581b90e860e9c0f5877924fa21d418f83528e87091c2698d2f0e3e10e421e8f4b1aae34ac075931d0e85355e038806f005200646ab90ed1ea243e2695c07100da00a400c8d2b1fa63f7c7a8d2ed06491d0e01e807103724be43a1832304ce45a48b98e5521691c7e69792b509a6091c038806f00da454c87a8fdb01d64bac1ca83a70e3e4be27a5cd2f256a134c123810700e201bc036806b02ba3d2c78c90f51fb6408c7a88395074e4a6c8b84f5180da01c47ed803d1e8e01b40388fdb00de43d406580c1266e42fc17b82b922020a447829117012e4c7c9ff91709e97009406581769e8f03ac9f94d2fa56a091c0658071004a06040c18d2f02ee408a697c0250302032c12384d3087205dc6974f2fa7e64a92795c029003215842024de78ac21272697c183030201c4060806f00da018400c8d2f1bce400c8088f95203602b40dc8493090a125481083b90112129480592a505a248da78ec36d21853c666bd88a89d9b091c083806d00d6057272fd2a3012d38d60658025033a05da714d3092549385e075811e9c0b43dc038908f04ce428269fc0191a7d380606083b305ed37860658071004a06046d9c1771bcd134e035807100da37841238e4902b238140dc80eb255e49f43bc92b51cca35ec0f581810312134c6d94d7b8b1a07fa269c06b00e201b46f081b901d64abc3ae87ab09a6380471a44d380d601c40368de1037203ac957927d0ef201bc71480cb004a021c16b905109a635ec0f54e0181820064055829100de01c40358e291c020abc70b8e3d04ca0b441774e0383120262700c0c100320ad40554df1810e082438a4def808602626dcc04b24c935ee0c18df08b1f06246bd44158086163a123c0cd0182139c20a824700e201ac6dc8e491c8e10ac7264dcd80e201ac7018e09085638126e5c07100d6372c72d8e65086e39a26e5cdbd1cc210ac73b4db9882a091c0a98db89b9310ac7164db19b6e10ac6d84dc79c7610ac7204dc380da01ac6ef842b1bc936f62188e5e9b7301ac6e38dcc90670c7c0914415a56a20cc21c841500e2454c0a98f809a070c8c437491f8d6e147a446c29f013520ce20a824700e245140a98f76882b10cc12380cd018201c420a84e711951056123842f0866054c95a8f7a864315d4417875e848f00a400c84050642054c1234325917a0ee2123c32510662234259832120d201bc036891f086a340c95a8f1d1eaa071c1238e950926121424a8f870772) (q (ReplayFast.packedGroup 6 0x126035801700da4ad46f28d7b1251009e00b8113019a030401383eb085e139c6e1402783fe0564036806b002e044c12380cd0182104c6e98ddf004e3794270871f08be11ec6d18de3008612b41e78e030e6e1f7c223402780d6005c036806f1bae07fc0898247094e37a46bd8e551baa012410187831bb60b4445f8da31c6a009c6e88365030622a245fcd7b048e062414f88d31e311e0e37286df0dc60ee2209c1590dca1b7c371806d00de00f42198435256a22f47f48fb51caa3eac1338fa1266e1cac39692a308260ee47df4413a4ba01b40378fb504060b4412984130e863a8471a8f99010a03b489f474383121d0a118c06d20d234a20d0c73b0f0608c2013c027018201b40358061003238d405780ab1ba212140d080ed1bc6374c1e781b724ad009e036806b004e021c0418dd91b460adc14748bd80da370c21784331fad163e2c786c29123065c056478189d613fa38ac54f09da13fa2c7c86107a3153c2768714849b1bb48cd86c082ab010c2c740bd840642e200bc24701d607fc089806f00d600a400c8159017a055412683d1002e020c04980430f02224479584051caa4d3c22f85651b4a3c6404c8dfb1c0e37e4452c737079e44fa448c247022607fc05e824d02aa0f4400b8093099a00a400c84051e0e12723c0c43100d6383473884650905005e089824703fe02f40aa824d07a210c4253906902b201bc03580171bf638ac6d48e2f1af602242498781064a38823c0c06b00de05646fd81b901d60094957905124fa0b4c3bc8e2503d606040c191191bd9005e089824703fe02f40aa824d07a210c4253815901d6018400b81b91af64abc448892d24fa2484828877905a207bc277c7230d85005e0148019080a117c25380eb00d601847038e0d01120f3c72a8df90092080c00b87fd088d0f460ac806b005200641e892b51c121bfc241c04301d622fa1e8d2b520d20564075806f00d639b47168e091b6e12b41e781b909260f4472092af0ebe1fcc21085e3064a39da1e8c06b1cda12b4044806f09de38b2126c15500520064202815520d207fc240848307720554242824d017a07fc0ac806b07a2020c6db8da71af622421e8c155090a117c12680bd03fe0564089824700d60f447048dff1b4e129c7068781038e06fc7058deb0a7a4d3a3c0c04300d601bc6fd82d100c249d414f8e551bf10f460aa848508be093405e824701d6044c037806b0f0236dc6d48dad094e0f42449c53d02f11e060dc824701d61e02126c47b04991e060c493911bdd179e34486850a3d13be07583d1837213ba1a6c1b920a1055695a8113017a07fc0ac8dcd0372091c07585e7069a35ec0aa434d87a205646e681b901d6032c03580250f020d3493e877903d206040c181771be91e0603581591b9a39640dc80eb25ee22940f445e780d602f43c081131b8e372c0ff81591b9a0e541cb8893094e179c72c489380d602f43c081131b8e07fc4498246915f0c7c80c489382b237341e882d10372224c97748a580d600940c08183223237d22f3c06b1a1e032c25a84b31cf239d40f693f70bda179c19785070d311e0605e81ff02b2044c123806b256a37346e581b9117a3fdc9758ef905220e5415c8db10086062469a43d180de01ac6e48e26849b033406084e0817b4ad40898435086610bc123803d03fe056403788cb049a1e0405e83d1220643c47a38075064a395484943d1885e10cc4658d2b07a222947a39337115d2296219803d01d6386c89a43d19a5610bc21988cb086a03041e8918326da44e415c8e0087a310bc21988cb01d639541928f2f225902f62178433086a0f4405e8efd1caa3c4205ec189007a00640138e170eae4a8c05e809687a310d4219803d01d601bc1e888f72206229486443d1886601bc76c83d11da123de2178433119600f407588f7226a0c9484948f7885e10cc465803d01d622947a392a5115f0c948524781885e10cc4658435007a03ac038806f1b8a411484187811d8a395445290388f031e0472a90388f0301bc822803d00c2080c3c08495090a0ee483d905301120f3c82c92a4914b080c1338083266e1cac938925d227e4abc20980b704a50936123811303fe10d4219842f007a0564075807100de01840148019049a37148229083092639542028ec520721204041933704064a7483d424d822610d4219824701d60934249811f00520064202845f007a01bc3ab91df25461cc470180751db23c441338e551da109362a58113086a10cc21782470196009412685650ac205e480f8f17030622bc45286c309da4b2238ac81109fd0936089842f086601bc87881b90a96091c01e80eb019a018401488f70ac611748c08089095a0f3c08f90510eae1d7c38a87f3049a108247bc1ff022610bc219843500de43c40dc82470182018400c80ad1dfa020c0c488a9115e1b0c43488350b2212cc490929722da33fc89648cba0d2363a277c2d120a107fe089824700da01ac00c802703fe377407592b51c9a10ac25393411c8e13bc0e388cb1c7223dc02180491b5e37dc70a48f7924e117c47b806b03fe091c0368ddd01d64ad47268113094e10ac72384ef038e232c71c89070eae4a8c766934100de388c68080c100c23c1c72a8e1504061c541e78e4b090212140588daf2646026a493c06b03fe4ad4726811308561e0472348f783fe) (ReplayFast.packedGroup 6 0xe7a6efcddf0cde19ec46d50eda5ba434e8d288610cfe4d1a867c675265142fe70b86c2918323047ea4dcd8ab2373285cc22f045a281285ac6b90b521a62852c22f045a282a4eec9dd1992154c4f249dd8a9a15644ee50a1a14225cc2a98b48a14315342ac89709bbf1a6c6ef50938d3636d2847c4d50b2141ee4d2854d134d1afe34d86be9bbf3e0c42186751bbd326635386a9193141de1148a66a0e30c0c7145069a0d227142ab89e4a0d3157c2ac8c8ca0cf0dbc8ca8efd10be162c8cc884ca0a7414c2ab8559138141662af8952a0a732242af89dea08f411c647855f13cd411e2ab8559138d41160f3890aa0834104597855f12e541062ab855912d92e5e5cb854d173140e655f854d158140d63508844939327242a6855313952726650855913911c8e39186bca0470dbc731502185ca3ed244cc6431089210644c884093fb08bc11689fca03b157480e4c858aca486a596c54f0ab6321246ec54f0ab62cb2394c10d11b916ce2d98728a03f0fdc27f501d8a9e15544eb501b80be102280ac6a91f0540462768fcc9def0c0c42a8ef6a0170fe47bc50098a9e15545a44c838a9e156c2aa8c829997153c2aa8cca9c4f079c713500381aa02aa7fec55d137d3fde34286870c0d3f9e1148a5c9fc73ff42824fdf845a28327edc555130d3f5e2cc86a925992bbe3548aee9e1b176c2ea84011e193f4e36286a71f053f4634c83eb0f0123b635d88ec9f9b1a7c9244fbf845e3dee7bd91949f6b07841cf4f998d523e627d4c303062d200e7d486d088ef025442c880308ed26fe0868e2c937b26fc7da89bd0aae272a7dac5590abe31e24dfc55b0aaa15744df4fb180ae02b27d5c1e726ed3e9e1b793769f430b941624e2d9d5238b2713c36f1c4d3e760af8ec29f33184435e4f958d6a1c1a6e1cdc30a053e0e3508db49eff47642e14f7b86064d327b8c59d1ec71adc34c490d872e1bac4864f558972139a7a9d2d306320c0c5b94a718c3e18545384f519c2e1b027a5c3011c513d1e90986c29e6f18645924f2f8c3226e2795c6b30d313c6e3e28d858d4e361278cc69b0d3a2d72785c3691bd13c1e0f38efd86de37a276ccef90bb53b460b18df29d9f1f0c766c15f1be539b673686c29d8b13dc01b4ec185ca0e7a758d30f0d813a8608390049cf31ab41b786ee9ceb07c40684e71820e057c0d84e6d8aca21844348811106a3b3a733c70d0e05396635b860c9cab47fc68f4e538d92393e35092849c970db496e91f91a3d38de969921325b938d6358860c87cf0f9c1ec85d29b0f1a9c6c38e0c9c5f074c07d81789c5b1b046e2c8610f5e20446e24e2b81c6139a714d34d0d85389e3d888b69c4b21843614dc1908a210c43091f31b821af270dc6af0e51385e75888609c1b13b44914e0b89f21a62704cf7910c1381e0988e0589f20412701c56d2185380602f823c9bef404c1cf4df5a3e6207a6f8c021047937be34286e69bdb0bd41664deb9be647fc8bb487f90fe1b02603c36d180d36fe6df91949bd33acc8ca4de5880208d42ec4de393e2043465e4de18f8a377e8f983189bbb1a6c34f8b449bb7072c0684dd9880212826ebc065203937561b6885a9ba71b14422886125b9374643086bc9b9f1adc3134dcd83ce06326e5c0f5023137260f38c469b8f350c6ce858d1b3537162808dc38d020c626dec6c91c6d36de36286a71b6936ce97186c29b631a9c3558af487c714441f14daf8d5a40226d6c05f275936ae3258f52829307040a440298c2200a228ac6db0a2936a604190889b4f019c88d477d838e1df26d2c4ab273d241e2668906911b01144464da3886a36f26c7c5611b55363625a912e8ecb010c3b24d7b8a9a3c2a142c2d90509355e256919e9a7f07248ce4879807621e245ec05f11791be625286f8891f075c2474d3d83ae224a697c0431c0513c62b284f09a570dbc426487580ca21d2522c70d148934a63248f1a8a77075c29d41ff8bd607fa67fc5e50e252c8e04280871be529161c29096936f00c400e823c92c34e0c000800f09a1256e35992ca92ab003c20c494b8b3e19242ea4943a19e18da497c051258121f614993708e2721f4389492d84123cda494c57d1d85249e02d8118920f10cc1f648f78d72167430348d381ba0bf2465cb2318be04344db48bf87f20fdc522453b820614ea267c0d3099d22f615685d11153083c11d48a58aa6485a3c1c5a9006d1c7e353922d0dd91be61e684610889124e2f791d6891f130c29e8588864b0c94247895b045a2582247c229045625d2192c94312aa08bc4a242478d6e181a118c1f906c61c341e041ff8d1a1a1c3498113a43e0972030d28f0831012632085c080531aa42cc8ecb0d79009e2ab84748033179491a401780da01ac00b81ff0226006401381591ba5009e06680c109ce10cc03681591f410066013806d002e07fc089824700de012401e842f086610d4118801908be00a403092b51f6a3fa475083251c0638a47df40618ac24d3c95a845f00de01b445e8fb51fd23a847cc84811caa020c70180ed1fc622947d54029803200a4249848f117900a606680c109ce117c2178231086601b406680cb00de018445e8fb5092a12141dc86e71fc63efc04484ad079e0b44952872b0fbe20dc22281bb037a14847e88fe70df2162200cc0cd018200a400c84e1080a22f2209c5650365))) (q (ReplayFast.packedGroup 6 0x51fe04680910a8d51f6a1b943ca8f71a5c7ac547986da1ec2a3bc68f0d220412057c0d3015d51d6a258546a8db158ca3650118a9e4042a39c6950d1a0d22a38d25b0e5951be3008698a8db4fbc2a3847303ae034290bd2170aaa156c628546b8b4608cc2ea546983964882a33c1cf0351391686d82671c8951961b78722a5971aec96554638aae2852964d2c91c19237646e8b3b0aa22caaa30c30528a944c61149130a8bf0a4c1cc545d8d922c22a2dc6c70d922feaa2cc6752405382e35b8e0aa29f1b640d9514b86da45f289dd13b22961bac8a7544b8122512aa2bc55514c151561b6835a955f2ab42aa8aaea8a715542ca5451a86e3ae29f1c17327c53ae627a8eb8a7af4f5c2a252cd81864b32a1dc59f2875447e88f8eeb053e42a2a1dc5d52876513e02f85d2a22b011c88a52ed8d2a0844976544d83aa48826acc0311ab1512e1ec80369ba71a6c6e95449801620da1f2c3e508b91bb62cf86ec8f631ec418b45258f862154292835a9bbb1a846ee4347868e051c1a754478d5a3d22a22c36d073544c68be901322ed44b622d8d289c833904896842f22614b467d492d11e9150c60b88542a53f1a9c94f8efaa7ef1ae4a1b8698a5bf4fdca184b6986da2da271cce391c2a4b7c8465443845209e2a20c22922ed332e617836d17dd32a66548cca81ff0d2c07f8698a87f030c1c74e49886210f4724543d8d76382aa1dc59f0c764c4c2ea4db58d362ef46da5437861e50da9abc115024e13e49ab8104a873049c0ae542d89ea4fba71cd42d1c711bb63768636a86f0c4401b5435897a138296bc6a725ad0936353824ca52f019c94b54338ce613faa17c557285d50c65e98373170550be26a8594a85b09c41328e22a85305c40f881aca84b3944892826b21cd507e35d84f906221a62a0ec5690e3d50660f881dea43b1aec90e5417860a38a2a06cbf122ee2d1aa05c0a9113d502609683449b7b1a846de540586da0d6271cd0d125be38e29ffc31307b925860348960a7f32f241b98b7ea7ef0dbc1b68b76a7eb158c0b885468de70db41ac92fb0de54fce3de8884a7e303dc07c86989ceb07dc73a53dfa7be43441378e3887e315941f853ef8ac615029f5c4f707d14f9e8bb836d1ca94f86182830316e14a6e75592dca403480473c5207849647aa376c64d0b3e1bb42ea82330ba6017c31d83650d464f9c9035287a5361554943520787b21314048836508ba432c2b2891505fa03040708037200a03d40d746ed8c9a4f84307859f0c9a18ec26284430caa0d94351822127d617b42f7870f0dce152c2b1856508ba0f9434c8301240e4fbc2b48e29062e1eb4376881b19a219cc29553ef8d4619341b2870f0dce15942cf863b0ac61174019823307ca1a649f78312826704cc0ef53ef825a147a9f5c59f0c9a4fa631d84c50cd94f9e2b187a6a7cb37d48bb520796ca2d345aa8b2516862cd42b69206a7c713f42a153e186ca0b2c162809f05f9398e1b48e62a7bf09b413b8e22a7bb2c0c508824b15bd1bb63d687b7233221ac37686bd19e54f6e1b2809f05ea0b229ecc61b14114f3635b8608a7931a9c3558bc0a78f18445b050ed845e43b29e2c0c307214efe30c861b14954ee61b78398a75b186c5214c5787f2315a9d4c74109b5315e1fb8c569747153c5d150cfa19e170a9d1c6b70d321e0e2d38782a73f1a04296487f8d4e21fa52cc55514b14e5e30d8a7ea6e31a743219370a7231d0426b42478d2a091a9c1c7df0e6d4e068058860a6f316143815371845e47f29b7c61b14514db6308861b14d13bde3558ef69f273e4c281534f87f20fdc62a534d87f20fdc6284ccb999632ca9a1c0a708253f7e1178fdea68315545a14ca98aaa1534654533582be06b27efcfdf15254cbe2aa9038a65334ac900d2011f514a962aa92a4a64715542a68ca2a63f08b4504531d87ee2e7a987cb43261b0fdc38a52f7a0260c6209cc139027e06b2977c071280d4bb62e9805f046d4b5e360919b0ddd4b3606784e0921f13dc7954017802e243a911c443244536de34d8db69ec713ac7b152cb89ee1a62903c3f309aa481c38a52c9903e204c38a5237a46e4b0602c81b0a56b0fac38a52a58a9a329272ec1591cb94a8617393aaa5374a6c657529d8aae1554595529b8ab6322a943c55718f94a1626685690b21175e2ce85d6a4e70d4479f52658a5a320e2b4870698ef320c63b525782be06a2924c3f30e2947b68f686c0909713b44255237835a06c406a80aea46b04b4950522d803e00d42024c77a45a155c2a68c76a45b31e42a88ca0a43719cc7e648ed8d4623b290bcc4d0aae31728fece570f6e0c5c33d86751b6947662769272a2731a8489c519389fe206440b87b710d2464a5cec6ab0d522e726ecc5650c9e029c6ec519f8e2a2d328cec3030d560ca28c0c5550a9e33228bec2eb073145ee66484ed196145ce2aa854f186545c60458091017e0324943516d8aaa1412653c54d194d32160718c84977b1a9c35586a9177945a634d88449b9f373c34c5159943e187c59251558c2e2d826d9c69b1b654546046808b036142460449090a28b0b740b0513d8d4247f272bc86b1cad44e636188631c5219ec42151358daa1c12899d201063144be98686eea24308a418b511b82be14c288bc10d1b9943e61148fa8a1ef1aac7c150118d8e4042878c8450fae) (q (ReplayFast.packedGroup 6 0x9d4711508ba7be5092710d2ed04712a665758a99045e2eaa5b8c36d06de2dc270ec5550ab2253a709c10102ed383e70e8e212116383c70e8e212116384a5b4c36f16d129065d08bf106d230c2509ca1313fa2902710ce1d04e609d41348e209c1f09b47074fc59f8a1c52730c43308563982ac0c4810a6653eaa97c1e711494f5e086952ea3f346548fc9190a44f1a9c91350f18d3643c2791cf231a554bde06480c7012202349eb51b18116023c36a86d9059544de32688fc9fdb194c8d84fab8122023c89b4479812a11e2798c5591f553c8618292f687db183c21a83ec86af0d5c7904eb59d6a3fb40c38f30a11709bc13b8275211555fe1aa8398a2e3193c8b84eb7830e3adaabec0c700460e2aabdc18503d555e62ee8420aa4b1ac42d29524aaef13d42a44f0d8c9e3c32abac40d013a1272ab9c03500660c4aab8c64f0ba554ae2ce952aaadf55bc4cc8555132955be2ac855d17d155b601984fb1a8253c42a0556b985215644d1556993a615544f255678d9e547630d951caacb15642aa89cca0f741ec5f98559132d41ee2a9854d133130ce83d85590aa630caa08c57d2821558e2ac8844aac30db4a579444aab73444aad8d9aaa9b10cc21c954caabf15a4787555d889e18d2aa6d54d1b25556e2198d92aab34f1c5ad4515805a023c00d808b0a2a008a9a3c83b21734d1c33f85c4824303ac090420b8406082c18b507794362d441158a8a959b42e483b8accaaaf19fc18b555583120c92aa9c6a30c5155463518051047a083c11c86df0db64ebc17882c8a7334e64a62554f88fe036425c84e2a5c74b8c7cc55278c86549aaa6cd9100be54faaa5c20305a2094a62ecc5d021a26d23f1c7e90fc555262468d32aa8f4a8c04c554581c20b329c2c02f2709550e3558eb2aa83014c9f6553f8d464fb29c2c6dd0d461b6c00d809127094e6e36e86df273554f63518a20aa7718a49e655398d5a1b141b99226aa6f19342d28636aa6b08b494d55338b4a54c633286369f430da48c8839904fa3e82a97c55d227944ae182912aaa5b1834283902f06761a62a95d4eb0c1954a69f88036aa4f08bc8674f799ef23742a91c6990c1a487ca9155258cca181aa91c33b04b554860b1885aaa3f00d412d551d845a433aa8dc6651489546632885d4a8fb51f401b551789964432a8ac6b30b0e1c1a945c3730d56185c721928b25b9529e26584c30e5d436635886650c11425627a83e49c87092ca534e1da12a390c70e5095a12a09ac13390a6a12b425413890d8860f0c1c18c55138dc21b8c0d75333a9ee09c499950ed8d4e190c87655118ada2502a86c1890086025c3228d2e815f1b8437282c8809b01340574ff386e60c2c1ac4eadaa1a3fcc756550f8c9e176aa46c08f291954360c48eac9d4f06240c18ea699ff12d467f550b83761d32907d19106d2483a84fd09f2166449413290e6a13f427c139826921a1427e84f826d21193cce38694890e0d3c8e985890a9d7b3af474243c5878a19b275ecf23030a3cca756cebd03063ab27f9c1871fe5288654d950b14f9282e53a8a21045e282a5aec22904562d7254dd50d2a1e29ca540ca8115da08a454d4a81845a08ac540550f8c2229e2a86c6170c36339aa85cceb0c2633ba30ec61d19d50686022829f03422232a7bc03f29ed542613b807caa0f00fc03b550584d61e2aa81c26104ba0ce490f55018076025aa7fc363035d53f6261853d213553ee261909aa9c71744a7154f9a2de0a3a999d33305d953de1388074a9eb00ec03b54f386160d6aa78c1d702ed48e616a923920394ffe01a803327fd4e4e0dc9393023953be028823d046e53b632885d2a9d7085412d54e9801e005412054e7896e12ac2c854bb8c9252ea869c4551a81433e8698671219d434e86986bca6434c8403d4ef78d423bdaa72d4df286e4872a71c05f047d53862ac88a0a9bf169c212860aa9bb1a7492186710cde3dfaa6dc4c308b9536632a884ea9af07d4a6ac3830779534e22d8540a9a3017ca2554cf8afa50b2968c6ad25a153362f285e122ad532e16887129feb1ab47fa884ca993072c0bb5255839e49529adc06326b5531e0e383d2a74b037c03581dd2749531625683cf0831530e07681b702d90876147821d0c690ec61d883a50dcd53060e3811ca97f34bc3b38874a97b037ca1a54bb8b3e18daa57d4af0fad320e1b38c82a973155471654b78f861f5ca2254b586d252aaa59c557108952c62218634a95f1f0ca5554ad821a22daa55c30506b552a68fc835aa94f0c2c19454a58caa0932a51c15f10ad460e2179182a94313d42be851ea93f1574282549d86160da4194549b8a6618d2a4cc60304b91d0e0218742a52b129c94a501d85aa0bca1f8c0a907e1272680e89c89bcb194c6f24d8f8c96363a9f1c56327c551ae328946aa48f1b14a2d4f198d423c62905c2e1248d248603389209f1706dc905449b80ca3e2a24cc49b0dc21262a4bc439008201da3c5c78b0e6201d4002825289a34a5421991df023e004c00184d0a40702149264df79bee4b4a44cc69d11313f3e2c88fcf2405525617a80d0a92715444215491821a4b4aa47c05d0809523607192c6a3eb47d49694eb39d661af2a45c44d0a8152261c380d0a5ef4bdca22548783ce15642c954858ada21326f6c09f1bd9520e31b87510c1952060458091093d) (ReplayFast.packedGroup 6 0x12d4af592b32a0e10ccacbc4e71d29412608d8e991b423a3468a90491d0609c4744818b1d360b848e68e910bee09749178e870a36021c74b84b71bad062e06185f105f60bf49178361031547360da82e1096a126c6eb808720ff003c74384210bba48ba824c11b1d323684106912722be3a442ee85f11d3612d42cd90491d1d046e6d08e8d036a032c0638d1502363a6cacb82751d063a2c106923122be585419c8331063e17742fd8e910d3210d4b098e9703ae39fc83e91a1239a1d7c8ef8e8f0fe61cc481b807709fa001c436841b1d2a12b483f559782363a6c6d08e8d036a018cb0b831f24623a0c01f826104b653ac03a860304023a1c39592b31d220b64af592bb09663a5c0eb95971cfd585e6d081b52c2e3a0c01f95ff00e9585e08d8e9b1b423a34b0a8e91086a584c03e8e970e56075cb08d2712893468473f520b9b4209dc746839705a648c4741803f26660a4c743876103563a442ee86311a1a3a4a08dcda11d1a06d4b08811b1cfe075c74b86eb24163a2413b93cf23ce0c7c3d4923125664caea7b8e82a417368408d8e7f03ae3a5c25b96111d1a06d406580c700c6345490582751d063a2c10692312c26457c18f833906623a442fe8699020640dc747932b239a5124395520b9d2e12dc905831f24623a0c91e9279a9d6021c743520b9d1a3a5c0da92790fa2482a9e7c39704ee4f3c1bf56158c06457ab09c1b5018610d4259896105a60b647448e872c1f0ab417d411bac2206d46d0808502363a442ef84b5086a1c640928275041a3a0a08dc1e10236057c0ef8d150a3603bcb088da1024a12ac2588e951d26583c1ef81b5019623bc6d08d1524620c7c8e68e8f00be46fca2594370bfa50f2092c0ef010a06d409256119b420b6c17082d51d0e3a34744821503b2075473e8e7f2202583e741803f04ea4d9ca12c31f04b54e1e16f826f0946131c25d84c10cc23a5c74a8e93087a4e1c2b984dca4c7073c0ee8e81284a3a5a28ec2db1d360b3c744851d24c55836477960b1d1a5834ae8d5d11d0d582e16982e12c15583616782db2c173a2474d80e5097e4dfa9b0c5dd26c15826a758e86ac0f130c74b56058fde477c09153bd81ba4ef47455043841a410ab01d15f04c257a474143cd894a0f34223560180160472adbc1c500ca0c8c2e7929124ee4adc00882568b9f002c00685cea4f7021c10480bd24f63a0c13595b6abfb473c74b55e79cfa0cfc746451d810e180c74880690be23a6406280c3017e14746d080df01b657cc74a8e811d12129c167829304e6579c8d4451d8c063a442f88e99007e10d413a807b0e561ccc28e87ab1d1242de167829305dd14760728e950a3a129c2558e910c063a6a28ec0e51d2a00fc2ee851d216e3a4228ec0e11d02018c04386031d360b6c91e88371cfa06f428e526381ba36840708e8101ca3a549318e852bfa578412e55ffa48a4c9aafec0dd1b42039474a80e11d02498c74295ff1d2257f412e55ff81c23a0406e8da101ca134474a55fd81ba36840728e9501c23a0493182191d09578668a84a709523a4428d8e96a4c7021c0dc82d704ce058491e8e6b063e12a42558e8b1d1a3a5c74d83a724c54ff6167829327fa4cca09ec1c7037a39f4740813d2bc23682afdcd1500620404afd8699287a1adc12f55fb806217ecae7825ea38b12a48e255f99d1649a474155f78022094a812c5f7204a10a2afac0bf239557ce03580dd01a157c618f833f234239f2af7c18102ed57b60dd82d3106d57ae04382d925214e3616882d71d124e3474355e984ce3a2c19b8e84a06f0f7481b55e7837a06e4ae48e96abc3576c7448271007e01ec39587e92bc23a14adf95e6abc3576c7448271007e01ec39987ab0e561fa4af085dd2bca579e74d84c5298a3a4aaf2ce8904e20b5491782ef2bc70a4c74355e1a6ca3a4c26295d71d35577e1d38e8aab1f0b640bb93112b1e39fa10ccd150432085cad053a589664e9474b55dd876e3a2aaedc43302ae3682424d5c51d0a212494795d70bba457aaecc3371d15575e21995d5896a107a958d2b12395574e9188e828f3b0b6c3ce55d1a9d6573e1998e8aa2c3021c8b055cd863e572e80c8e7eab93143c73e55c784ca09ac7418da12b8a098c74a55c5ab7e570e6d095c182b63a2aadfc2df04d633fe2198cfea74b12b42538e931d2a02449d255bd896a12dc74895bb8a163a5aadcc2d100ce09048d4820104120a441478e86ab6f4a0c6d0451d8a3a3a5a9c3c089094a4e1aadad5ad1cf956ce1388e82ab630b542ef8431094e107c3f895af905a1972ad6c1471d1504fe09f8e80ab5739fc0e1850f1d2d56a61b2828e9e4b17b47924ead86ca027c0d94c438c86190455e49139d5a244a603cc071885569e615836d17d556965dc8c4506d23022ad1d5a317020dcc5e755a386de0db45b955a18a22142434c451b8a2e146c90f559fa32a2ee2acec4810765566e61789af021a2c62a18c563286156662b284969f0f56647c384691d29566623784611d25565e1aa828aab2b1cecac9d27d09a54ede35193b6ab2303ac93b558fa5320a12ac6c05f0815562e02a8118ab13017408c55878dd63162a01c1bf280556163a084d8ab0748bc8af82caa84b12dc91e53df86a63602976d05109363856009841884d309a485990e704ce3942134d2ed04de09a470a52eda11a)))) (q (q (ReplayFast.packedGroup 6 0xac07f82dd1d1a009406882d71d0e0b7c74d80311a2a0a3c31782f5283e0e2a07fc0251d0a344c74a82d71d0e0b4474482dd1d1a0b7c74d80e9010234542658e971b1a0e4c92a838f063e0c447408395074e18bc2c680ff06864e4c73e4d8d85be19a474d4d1385be3a6c04084bf271928ce381868d0c6924860de91c48f1f178416f826f04a61e3c40787d3270d1f3625584b509623a547488e93012221ca1bfc6e91d0206e418f80bf1d12020403980e71d160ccc746960b072e4f3c1bf8e990f9a17c4959882ba2be4caa3f6c1c525660194af58e870e561fa40058013106e0b741698e851d121fb46d0922f0bba180c4368e908fdb4ef4a7547e7838a17d4aff87cf9a2a01dc219843d1d223a640ff95a08beb07140328001000e000c01f811d1d061d7c93e915f0fe617744368e910c063a6c29dc4ab05c24a4224dc0671d0e021c39588371d1604fe74681c51cfa06ec09f43e189ae117c8e183758a4215d20edc1db039206f47468e810513577c97841db886612d403482db010e4eac41b874d23be1cac3f981db05121794742915f04c23a0c18f803f00f6580c73e8e1529810a2604382db096a01a43f641db80d21d343f9936082930bec148865503fe129c2078d150986052474993650fd61fc494c87f9105a076c2fa83e11d0e0b6c6ab92610cc60a241ba81671d1a39fc29d952287c30a442618e9326ca1fac94c81db0562529a0edd22f04ba3a1c10081d985b60a1a0a4c5dd02923a1417e82fb06c2560c32886228293177425380690102179474d84cb0cda07b43748e8d03b24e240688e87011a08240a48e7e83b30b740368e7d038a0c8c975839506fe1f343e7927d2c024eaa063c49b08310206ae180c726b23a540ed8e9101023a140678439087a3a3c74c91bd0a1617742f785131d2e3a6c73e828505be56dc9018e8d03aa39fa063d3591d2a031c2548e9703b6062e2858e90818f4d6474a81b503163a040638e8d03b207540ee8e7d20fa3a5c957875f025f203c90640c7818e076c748812f01023a1416e95b6839b17bc313418b81023a140da81cd0396073c73e8e7f20fa3a3404282dd26e9031e2ee80c71b42055c74081db1d224d6474a80811d0a033c214840d07ae0f847498499011243bc0958e7d12423a340ea81dd1cfe152474b8527189d031e2ee81db1d224d6474a80811d0a019c0da80cf018e10a420683c907ae3a4c747808921de0104948935b0fce09bc1fd8e990b5e18a2063c0811d0a0b7412782491d1a062c06341db81023a145198e7d03b23a3416e81b503a639fc04293591d2a073474081db1d2e019c6c68da10866129c9d5882b25224a3c2c680cf1a2615da6c6ca33028a39f268bc42b1c7d344e20f8d8d0dd217743368e9a94674d6474a8a331d02129c26895c294674d6474a84a701023a140e581cf1cfe2204746428589660a1474847cba3be047a142c4b7095e3a6c74983df0925062e922807c825f144c73e41238b4a18c4304411b91723a3a065c6311d25031e0ec81d5289239f2040c11b018e3684aec8080818f031c08d81cd1d02074c73f81d91d1a048c06180750e561ccc95d87ab0196096ca758201041a3a1c741887d050a4d2c74440cbabb2046a063c11b0196031c68a803f00823a0c747820d04ba096c35c833d025e40da08dc11b031628cc748418b8102062c10c825d277a1ae42fe8e891d163a6c16a81571d020c7c09181b51a2a0ccc1988e8d0d320e5c8f387a50f960dfc37585171d2d28ce040831f02ae3a040c58e9b1cfa47344fdd5cf1d19107610c81258bee097208dce7d1b42046c092418b82461074ae0818b023639f2092ce81039e3a340e88e97039639fc091818b083a3a6c25b82e10249062e74081cf1d1a072c73f8123019e032c0638d131a2e083410a8e831d0e0d5473a81f51472251c519855903261dcc3b886d10fb60a6c4fd8ec10585046e6d08123247a3a6c20e820d042a3a0c743803f00ea1cac39992710f56471c746811b10fa062a8e3c1b5238d48f66d08123036a56f491e94990002000c01f92771d060b5416d8e892a0f44047435499824648f40da949900ea002c8d3549980c6048c0da923d26ce49ac73f82e103aa3a32040c25b01860202091d5c10245471e95781d520f9412625a8e9a824706d46d0812322be097491782611d06541c743831f04e257a474d808705b63a2473e8e8b29320ccc0a190491d2a3a04af081cb20fa49da091d1c71d32368403181b50bba17c42fb8e9b1d2212d40918e7d03b2074c0ed8e8d1cfe3a5c17086eb010a1d2a091d1c71d3217c474d85f71d2212d40918da10186096c1068e8304e23a2417e94999b423a2c1388e89076e0e9c8248e8082473a4474d85dd036a0c7c091875f0fe61084007801324ee0b8416d95d11d19471e6d080c304ea09dc7418e8b1d1248c419b83331cfa046c8e38e80883b09742f894991d22096c0948e7d1d320c7c12e85dd036a048c3af91df0fe61cc4ae08da1086a01ec003841caa0f3a0c13a827103173a640c58e88a4c7144c748523d863e030c12d94eb041a3a1c741808705b648f493180811b4148f618f94eb1d0e0b6c043825b041a3a0c00f82610186472c6d0811b247a3a6425a85f71d21412608d8e991b423a340da80cf0186018c824831f246253ac1308e831d0e17dc2f88e911d36) (q (ReplayFast.packedGroup 6 0x49c1bf831f1d020e5c6d080b90946020468a8589020a39fc993875d0fa20dec743862f1d720cc474541279d1a0e5c6d080bb241648c474c8e830be24ccc0d595e2820b345408240ff9d02368406580ff1d0904162478e93095a3a44301851b04b903fe04087012b9e0e4a065c081004b21bc681831f28363a3200ccd150f163a4400c8e7f0202040c01284b5096612b474d8e971d2618b434c86fb091d00960938e7d01fe03a4012802b01020e8474b81051d36032c26580d1051242ec1a68e8085130d0c1448e8086871e2c74883431d0a576c0158025020a3a6c1d08e972a2e3a242e781571b42532c2ee81271cfa03fc03280cb285607140f68e8c8b9f041474d83431d0a0e8474b802500560a2474081572a2e36841358e888513041474d80cb024e39f407f80e9069904161d08e97003239fc3c58e91024e39f407f80e9004a00ac04081051d124eec74a82891d0206e42688da12be6130c8dc8e928513041474481271cfa0d0c74280ff0f163a442f28288820b1e2c74883431d0a17941d08e97024e39f407f80250056571c08281b91d02055c3ca8da12b7e3a521a1c0191cfe040c08081271cfa03fc07480311a2a173c74d83430196097c18f9277038a57ec74645cf8b9e1e2c74881271cfa03a401886f71b4210cc76085dd083e1fbc8ef825b063e3cd44fd46f7803239fc081878b1d2200cc00e8025005600c468a825b04ba4fdc2f58e99277a56c474445cf87423a5c0938e7d004a00ac0408e950f2a12f474080d10372037c6d083a11d2e006473f878b1d22049c73e80ff01d241444b08089085e3a4c747853d236d0e8601883a11d0a50942e74633a0324b3c3868ebe8b9f0e8474285cf024e39f40e3878b1d22006473f8103020203fc07480311a2a53043af87f324ee021c044800f1d0e3a4c21085dd04be18cc1a086988c57177412e45cf9d1a1e2c74880e9024e39f42e794c10ebe1fcc93e83a11d0a071c03280ff24ee57ac83f45cf87423a1418f81270f1615a400c8e7f020600c448f825e8743049c73e83a1064618ac74643a18f163a441d08e9b0bca049c73e81c701fe03a42e792768c5718ac74480191cfe0c7c74583a7203104d609a8e8c851356dc1448e8c8743032c1d0462b824e39f40e380ff01d218ac74d80cb20a118ae0938e7d038e1e2c74880ff0af31794ae381048197021c04480cb1d0d0e860938e7d01fe071c0749050820b3584a748420803304140938e7d010a1e2c74880ff004a00ac040801901a2039474a84a72499006600c8e9b024e39f40df80850f163a4403280ff0946131425f874d1d263a543f983a0820b006474d81271cfa06fc042878b1d22019407f88730e9a1fcc08284c5097e3a4c74a83a1879e363420c4105824e39f40df80ff010a0194439874d105e041474287a91d160c8c746831f00323a6c040941b1d2e0e4c0938e7d00323a6c0df80330102345437486f70af215dc29085271d261174315838b07520e8474086e70b1a11f474a4873824e39f40828e850f520c8c746831f00323a6c3c58e91010212cca0d8e968f533a240828e850f163a440938e7d004a00ac04087a91d1a21cc25184a7274a034485d8da110de3a023d4c1051d0a049c73e88810f163a440938e7d004a00ac04084a3094e034474a80df217636846818e8080331e2c74884b5020a3a142f281271cfa06fc042806501fe4b543a6923f0fe61ea474495c700311ea60938e7d020a3a1483e8e8b06463a3470280810f5142f69b28e92a0fb1e2c83e8e909c0b1e2c74884b5024e39f40df808501fe03a418f9276820b057c08281270062381412f410580620414ae7825a820b041474c85f1247a1e2c7488e9b20fb12d4439c1271cfa02140df80e901fe49da082c15f0f163a440938e7d004a00ac040860f020a21cc25184a701a23a5485d907d01ca037c740872b1d1249c48d0831f241521ce0938e7d037e021403280ff2756477c91e91a0820b51dc12386070d2604123c5c1271cfa49540938e7d10e64d2c7428e8b06463a3418f80810f163a243d4c3a707151e2e07f878b24061774ae08da104d6049c73e887306463a3418f95b90f5202141ca95ca8f5356e4179800d217a1ea29a5d23d10e54cae12d8e848f171e2c6d084a3004a00ac04080d101be142c74a84a91d2d1e2e3c5920310e60c7c018808104b63a14137826b1d323a242f787cd1d351e2e05c92030bba049c73e80ff01d24abc8ef878b1d0a4b6e30195bd1d35480e0198429024e39f407f80e90946131c2608e971d26071c8dcc08920a121ce0938e7d01fe03a443984a3098e130474b8e93038e022493b4873803a4b6c74a887323723682439c8731d1200cc27c8429024e39f4074850b1d2e071c08e91df0bba049c73e80ff1a2a541474290ef0c06040474d8e7f096e480a439d2db1d2a00ac0408872a5b756ec01984290bba13e40938e7d01fe03a468a81c7095249dc04285cf1cfe3a1408090eea4ab071cadd523d80625092702c3111c09006696d8018826b04d474551cd810209b41378e892be636828e3c6311d0d471637d8698a1df17f43028698a0fb3a5407280df1d12368421a95089d8300c412e40ff81fe3b044fd83111a2a0b8416c8e9b1d0e18bca1e4ec181fe00c412d4d8d8866570a3bec77d1cf90d0e2fd946e81ff3a141688e890102) (ReplayFast.packedGroup 6 0x17744154135895a02240038e9500de0334ae08da1026a3a641298e9b05aa04f438c935b0bba00fc300413dab8236840e48e8d05121cac03e4135819a57046d0808111de034425f8e9b0bbe0b549368105828e3a2a003c0072b82368474c843d019a09dc5254007819a57046d0841d1d22129c08285dd0be23a6c16a8135000e09c474188490cb9001eae08da1043200e40038041007e21b47478e830fe2174410687ab267a08ea09ad5c11b421cac3f495d6820b107474880cd05ca57046d0808122be3a0c01f827104321ccc3d595e504ba04f476d40cd9d12041474c80cd026a1074742413582923a5474480cd00e202040ec8135094a07fa09ac13f03b2076c74382d7010e57046d08e8b1d120334038813500c6020494892b7125a0c7c17e807901a107fe9af8e92827f3a2c7449317027d07660ed8e8704120b5cae08da11d163a2406680630946131c2648e971d3607640a3c147038e39f20ecc08725aa4c6c0ec41dbab8236840ed82671101076e74480cd00e204d40408e8b03fe4e240ed84a3098e13042648e831d2e3a4c74d808924960b7c91f820283ff3a2c74480cd00e204d40828e9901023a1c04382d7221648fc0ff80d10946131c74b8203828e403c73e41ff8122230c2f485ef0c79076eb078e8882933a248dd80cd829203342734149819a3a4409a80811d2a052474981db1d0e023c9c4937f1d0a091c0368e7d2b8236840ff926105ba0ce20ffc1b9038a080a0edce91026a3a5417e81ff1d0a076cada41ff84fa052406681051d3202040ff851b0c79052674a814905f9091e04092eb27110526066808101224dfc7428e91026a052474d80d100da39f48e381db894e57046d080631d160e9c746813f064657ac95b892c8293129cae08da1086604d403182df065a099c7418e8b076e0e9c7408e8d0376583c743849b2bd64a3c9aa841a819b3a4412382fd05f6128c09a810502923a140668e9503b63a6c26584c505623a5c749928f0112369c19cd5df1d19076eae08da105be0cb41338e831d160ab41d38e87027e076c9308872819b57046d095dd1d02128c06680c900c6020412993a70972344c74d8e971d2606f40449288865b570467f8da0856357046d08253098a42f474a414985f61b943708105026a128c74c95830be23a6c0a482b11d290aeea75923105950ac6ae08da10b363a3c24584de8293041474c95c11b42052474b81db1d0e0a14a75424785f6128cae08da100c600640408291048e1b8c17e82b105763a1c7418087040a3a2c8e483a71d0206cc74681bb2b1d091e17e8d1507663a2a10cc43300f5080e48f8e8c826b04142ee85ce820b57046d088ef020a17743be82031d0a0dfc8af8e83007e086474885df086a3a6c03d84c50e5604d47494203820a23bc04085e10bc63a6c9778e90820b3a2c08293172b8236840378e8504de01b473e8e8d038a39aa082c8ef2b82368400c80811a2a0cf4082826f04ea3a147418e8b26fe48c4106833924d2128c19890371d1e10ec101859b1d21080e7478e8d1d36131c26084bb1d2e1c2c24c8f872b0d041619e8e9b11de020408282031d0904163c7833d1d3623bc30795c11b4202049bf84a3084e3a441238435065a3a5425c84bd2c1a3a4c74b83cf020a1fcc39a878b24623a0c01f807a8f1757046d08089086a1e2c38c432dab82368421a88ef003234541968e832462083435c90371d1e1f9c02087a28f1f23bcae08da10f1e3a141bf915f1d060cb410c8e90865b57046d08435007e128c196478f867a3a6c47780810407034416f95c11b42128c4b08e910f1e0824743910104063a0a4b0c4350e250cf647795c11b4202040658e9501a213242628e911d264d943f8923f067a1df4686803f1d06457c742910b2a0d1df6ae08da104de09d47428601a2be3a0a19ec08111de032c74a95c11b42131474984c91d224d943f9873509963a5c21e89611d0a180403b95c11b42006468a8003008200fc7478e832462083481b831f067a1df24b0d5c11b4209bc03e491f875a3a02440ce892c1e3a0a0ecc2fb05220762439d6071d251f9e253842b28251ea67488e8505a201a425195c51d3613142658e931d2e02241e78d8d24b206f474081571b4253143f9873500f91e560de8e80827b0b9474d84c51d26132c74b8d8d079e022403484a3041a08547418e87059e04f492c478b838e0724af3437f81020dfc9bf46f783d257bc73f437f84c2039474a82859d160c7c19b8333066239f43f38e8c84a711f406f8da107423a2474c84bf1d16123c1bf8e8504d60b442e785dd0bde3a4431482850e2610bc74785d11d06080c129925d0e5653da142c2851d2e0094ae445cf8c4e3a621bfc5f104c219b419b837f1cf9146e2f88eda891f038c23ec4bf09cd0ee61eb8492874312fc1bdc0e509cd0a26144841d1d21086610c825c86871934166428989621f7c1e78d570a421fa4abc92710032020413092212be239fa09ac7e92989049e9108e7e820b10d481340ff837a448a065c0e5258d00967408da101960094744813500e23a442568e93017601bc7428e8b0182128c68a832302c23a0c17d82bb077211f427240cb81fe02049d380ca81ff0064016801b005e02444778e931d3212b474885ef23b50096040806f004a3a12065ce811b423a24251808101a2032c74280ff1d1a))) (q (ReplayFast.packedGroup 6 0x2cad68e7d2b823684031926b000600fc93b8e83063e48c2005d5ad1cfa0014ae08da10032020468a80870112021405a800100163a1c7498e7f00ea085488c872b051e4884938864d0a6e047475683b126d1033606681251d1204f41ca87a1019a57046d0807502c200040a4413d824a3a24066800d2b5a39f400295c11b42020409e8149038e06e474b8e812176051c74895bf282a3a6a0b0c0052b5a39f40dc8e812176071c74b95c11b4201f4aed818a8293049474495ad1cfa570494b8da0827b56b473e95c11b42021405a8e7f115e1e32092c0cd001a56b473e80052b8236840708e8103721e34745831f074e041404295ca820b56b473e800501c23a040dc95c11b42018c8c540cd801a56b473e8005018a02fcae08da100c609ac8e682671d123a647418e8b01ca03841d38e951d0206e406688370e5604140019050819b56b473e800501c23a040dc80852b9a0332082d5c11b42525c03b8e8f0866174402f93ed1d210036ad68e7d000a0314ae08da100c63a340e2800d1d12039474a81251d0a0c8c735826f02c23a640828e82824b003474481251d1a0046ae08da124623a0c01f80052b5a39f40728e95038a018c12d94eb042e3a1caf592b30f9d003609295c11b420034138826b02923a0c1068e84801b57046d080632b5a39f474681c5001a4a4495b927d027a3a1419181d900223cd209ec1252b82368409e803f2ba504f6ad68e7d1d1a0714ae08da100c600349354135ab823684020813c801b049474695ad1cfa021c000800d1d0e04d4741820f029204f4395925d03b248c474241d9864609420a4d5c11b4209ac995413dab8201d46d04135824a56b473e8e8d2b82368413881351d0a0c8c45a4135a4f20496ad68e7d1d1a071400280c12b82368400c831f026a3a140ec80870112002c7438e93042a049474794d11d0604f474a80e51d12047492294f6824b07640058001063e56b473e81c5000a57046d081251d12039474a8439234e01da092c1d9010a39fc0448e93010e3a1c005831f2b5a39f400295c11b420064040812521763a041cb95ef25f10496ae08da103da1fa40a487330f56049474c827705de0a443a84125842a48bc09281da829357046d081490e7e09c474c922f1d06449c0ed41edab82368421c8005018a345439588050e7e3a649178e8b0bd61ae4198869909b214fc22f83e483b30c7cad68e7d038a57046d08063106e4a443ba927d027a07620edce910bba1f9a0ecd5ad1cfa0714002801901023a5485d80e51d023a248d083970ded04fe1069036827b57041428da0826b0c7cad68e7d1d1a071400280c52b8236840318e6b02c209bc1358e831d323a240728e95020b033441b929124ee1cac95b80030022525c03b82571d1e10cc2ee91bd1d21033600280e51d2a56b473e95c11b42021c0058e87023a22f48ef8e8f0e62525a036c2ad05f1001e2c68576800b00140368e91026a04fa002c0051d0e023c0368e9100e2020406895c11b42018c06680071d0a0b440368e9109823a4c13584c71d2e448c3d282f3072a02040828e8d027a1ba41c7413d819a001c74282d12b823684031813d00da3a442608e9301121d343e984c90cbe3a6a082c0cd000e3a1416895c11b42018c0368e9109823a4c13584c71d2e448c3d291e7020900160028e95027a01b474880cd000e3a1416895c11b4209ac0318081010e08248b0916b2522177498d882d2566052474783d723ae3a6c91c828b0cbe0e541b6837d1d190526020843900f500160368e912b82368406680071d0a09ac00285dd237e3a3c020814927f61fea0a4c06d1d2212ec00285dd08520f240a48e93027a4e54223412783723a02002c1491d2601b474884bb010201c400293891d0e001c7428209027a033416895c11b4209ac00c910b0f0e4a643fc828b09c6117c224852102ce049a002c1491d26022400280cd000e3a1416881491d260224ae08da100c604f40368e9104d617748df8e8f008249aa002c13d019a001c74282d12b823684135806304820014935414980da3a4425d813d00e203340038e8501024e24743840d0bba49ec0a3c513027f142c73e81c71d2d04f6251813d1d2e12a4acb413d80da062a09ad26300db01b409a8e7d0a1e05043ca8e96826b01b40dc8104823712e445c406d819a001c74282d100da3a6c25a857880db01b474a80cd000e3a1416895c11b4209ac12984bf0bc649b474986311d0e442c92e872b0e7e046a036c40f019a001c74282d12b82368413580812b7e1ea421984a71d361c4c2ee81351d0e023c068806d1cfa04fc445813c827f07140a38e8c826b001c74295c11b42033413582d1094e10cc38985dd2b7e3a6c20787a9026a3a3409f81471cfa39cc04695aa828f071c0f68e96827f001c7428087094e57046d08433019a0b44135813d80c650aa09ac0071d0a021c25395c11b4210cc06682d104d6018ca1581c52b690416740809d82b23a2a003c06f019a57046d080630102001c74a927f1d26022404e8e91020a12b41e7827704e2094c7418e8b1d36457c9349231066e0b542ee8e8d1cfa0714390409d800e3a5403780810976034401788ef1d3217dc04e4105800e3a54afe80071d2a0334ae08da1026a10d41298e9b020a0b541e784ad011257046d0806325224a3c21082d52b8236840318d5f0e56) (q (ReplayFast.packedGroup 6 0x23ee70486c2833b06746f348c38f7a0ca245fc8610f8653ca3c7c70d0f1d1abe3578e42917b1afc35e86771d951fce3f987e686ff0d8c1bf48b983ce3c8a45ac259043d22be27690550a5a222e08393349103156c805487d8d46435a439c1d502f521be086949e90db1a5c187817728e9214e086855d03192126669816313e520fe08094c8906706f40dd90c2905730c408689b08ff71fdc06885831e651fde2c086691ccd1fb6a36845901a215fca1847cf8cca1cbc31e864d0ea11f3634e869f18bd1f2e07e83128f771914ab147a98cda18d23d2c087257d1e8e02e84088f4318a47b886268f2b55cc0a5434b860a0c6a089c11306951e3e24587068f1b4824194478b8d561afa3bec6491db11d86116871884070d9c101473f8d920c2c42a47218afa0c5627a8f0e824f0c54a2a80ed1a3e5154093902889b3129c26c47198d42214c368883f0f6e1bda389c643045e20ec3d786f7aaae170a335c5970ce223ec31b465f819a1a4c869465b86da36dc77d887f10d6162c32d462b86da18ac43f465b8fba5112300cff5110622243d787c30fba1804969462b8ad2162c761815f2ac1181e356836f06061a8436288450da21bc489e87bb0fae1f242b68f490c03511478b94548beb3aac77d45cf8aaa3e0a2e0cf4d20763b4c7d690c721921194a5f4421886e10822d3d34f18c20fd463e459b8aae423a268c4a709a115e60dc81ea8a6f1a8c6f294508183167c066864f1db2363c02b82b5018114762f882608a3719ac381449b8c221aa4940448b8e1a0f041df95170e0911de90a88830f8620749cf835a889305dc0be81d70a810ece1d9841b14a5108623785bd18a510760188035245a3c34204441b948e0ecc1f98a48876722fc52343b1a8661b021bfc351249d0df61c5870686830da41b98c18867b12e422e433988c2119c9564055835e01540d6432d80b6015c0d8432380c609ac168926a85e7210c33b85c081f303e476242ef81ea05e2158d2df17850a2e31d82cb098a432a144c61914e10a16325893a84a700d4147425184a2094c6ff82672079094e13882651bf509468188df904d640b2123c22d04830c14940423b87f2012210bc6772349080e13e835883ff0d940d641ed8b4e109430341dba286443c1aa901683b3194c16182cd0dca18c424e41ab8bee10320c5c0910986441a00cc0191dd23b4c1498ede827f321c3208ccc80df01bc09f41618aba043497285048293191423b41478ca2176209ec655297504d67f98857050e049e97a816c824b0dbc8be4105822a4012066c4551a11030605580d923dd02eeab4855d0ab232c205ad181194e32c204ec0d901550206329940a80db0d8c1e140198032442414c90a680330a7c14a909c80231b5c8a7400d83aa519a005c0d7055e0bea002c44f0c961cba001c00b063e004474295ad1cfa000c00292311d061474b04400b80223a14ad68e7d2b82368404e8003000a0064040800d1d12039c16a82cf05a6002c74d8e871d1a3a441298215086a542401296110e5500360088e85000656b473e800500da3a340068e870a3a57e2006c06d1d1a0044742800d2b5a39f4ae08da1013a001400c8081042a009473f9367007200fc74182ad046d01b600280e51d2a0044742800d2b5a39f4ae08da1000602ec05b82e10bea3a6c03a872b0fda2472012d119051e48842b18eac80233a2c00182d11d120b7474683a706a656b473e95c11b42004474193370e5649c400180b71065004600182dd1d1a0b4474483a705ae01b4743400d800657046d0800d1d0a0b4416e82d704ce3a247468e871d063a2c1d3806c801b000c05d8005017e57046d08081001a3a34169960b1d123a541428010801b000c05d80b48017000c1698e8d059e3a1c16a8e9b05a23a14ae787608007001400580c11d2200340018105217500360928e892b823684135800d1d09000e00595c1024a001407380251d263a040608e912b5a39f46d080cd1d0a000c395927124ba10342ee95f7023d0096ad68e7d2b8212c4257802480073a040668e852b5a39f4ae08da1024a00140738e89001603047488075026a000c74791bf0bba1f2ca8240cd819a574cae08da1024a3a24066808129ee1ccc3d581271d0e21f49fe8e8c824f1ccc3d5872b0fee049474480cd00160304748800503561d842ee8e9b203a479c1ca8e8d278a1ba432d400d824a3a2400595c11b420034ad941258016001407281251d290336005831f019a3a1409295ad1cfa0014ae08da11d2a42ec0728e8110de3a22066c31f017256b473e80052b8236840668e83024a3a540728e89252653da092c0c11d22041625495ba819b0304748820d25b60972060d5ad1cfa0014ae084a7096a12cc74a90bb004b3a6c0128e96801b0834ae08da104ba003474482771d32449c2f890491d210036002808101ca1f3474a8e9b094e180c748400b801a0334742800b016b573cad68e7d000a57046d0826124623a0c13882751d123a6407280e10bee3a5474084d11d21002ead68e7d016a049c05a81610e661eac39587e92b5a39f40df8e7f001a0334742800b020a3a2400c812506760d040a38e9101823a0c85b8e87042a446414795a90685030600290bb018202fc00c8d15041a04fc747862b0fcd049600280b52b5a39f40df8e7f001a006488c81fb203102d600680cd1d0a) (ReplayFast.packedGroup 6 0x1b8c09384f508aa167ca0f8448905730c47fe8b1a824f049c4e28c7f166e04346fe41279322049c5708af8824f15a4093859d19321b0442f8869233220d49a98c8f290e271a093c56909ea1484a0f8eb908920c0449c860f12ca1b0c415886110be21ac11087af0f8620448cc87dd0bb20c6409383eb138e21bc6404ae197b63ff44c949c1938e3ff46404965961a2be459c8f1d166d20ae1808f4b193e32345f289c5184a079ca3c475d90561d7427a86e50a8207941b28ec308223dac1ef80710d761e84a3f8361052222fc0d5834f0d2a14dc4b2499198362c347fe89a092cb326c59a8c7d1d562f8a45fc4f50dca15041b28ec308223dac1ef807128fe1b8c45f88ed1eae08d4a1b48bf89ea1b942a083651d8610442068f6a91733c6ca30482b86ca1b943d0882a9113569c65c482b89ea150422a87bd8f7a324c4e08c7b1ffa2cc23dec5a7166a31f45f1816113851d761b286e51d8618041b093048c0313d437286df0db215f4a088e990c5a15020f2c3610dca1b640f2857d1d1a24a20f2c7a10d9e0d941b08991105622e40f2836906da263c520810d1c5a0ac20f2c96510560d841b287a113220794132860117322e0c658460186ca20ac4b281e504ca0d843d0899103ce260c5c189d284cb32cc0f389d483cb259445c882b06c20d943d089910d9e14840f28265021a079c7168ce484cb0c144fa898f1c5a3ce48ca8f17117d07964b288b910560d841b287a1132213d429086e515c2079c0f282652956057c2a185690c0221fc4c6426585220d841b287a1132222e4182882b0f8a218c1328efb131909963e187d70f9222243e287bd23e63ea4a2391eb1cf20c641cc83d305be09943ae4ae1860a1b3c2908ae10c0215a40de8ec302be52d43e287c923e61ef44448319288e39e425b832095c3261c0868e2d175d25961b083650f42264445c830510561b3c27a85210dca0e6c3eb87db0f5e1f0c41a83192956057c2a185690b26259408689e70c02261a4b2ccb30c022e6245cc82b06c20d943d0899111722bd44b28aeb03ce24ec57948b990560d841b287a113220da445c8de9170625ec0f38b5891732d9c415836106ca1e844c8830b0dca2d5c4bc81e7117215a4761815f296e5152415c36110562c643d0836110562b8458d836513222e0e35683730dca21fc360856910c23b0c3e194a296ff47d4429482b86c20d943d08991060a20ac6258b832b364b7c5bf85691d252dfe1b083652b362e0c18286e51d86057c6f094f290570d841b287a113221b9427a882b12fe3ff45bf482b8d561b04459886110be20ac3e1919906e6215c740884c93231b3c7138bc915ee26440868e2d17a5389e7138b0912ce2bfc56f836f03ce37a45834e278d9e13d47628e27021a3b4c4cf4e279c5a30047138c109d8b3b145b64ed3932625f44ce836f2abe21fa713ced306061ab471388db13393b4e5b68e2d16ed3b2e4cf8bf11ffa3042762cbf117de26547838be89d832fb44cd810d160918061b4830b0c0234aa745c10d1d153a4e899884c8ebb4a343ae4e8d8d661c1c0ea837c9bfb2cdc4e28be5184a32347458c9e85b30b7416c90cc9bab2dc461d4dc999c237244f8432f865e0e324dfc2211ba91e86749845f0a420d941b086e50dbe1b643d089bf197a30b45f6859f1bfa0c1474c860f0d8632fc714886110be21ac71b87c323321f7409349bf8f421b3c1b28e8d181a26fc4cd4e8d8f420d947608c731d1a27c2760c7a11d26117c1b2836105223aae18286e50dbe1b647fe859f1bfa255c4d68e990c1e189c4f98e290bba0db4725822310fe213c25b879c824f0c14a2a81270306511274fc59b13cd049e182836d28aa4c049a981c3024d1e863d08b629d370db443f4e9989ea15f449486b30e0e3cac74bc1d51c251e86749845f06ca0d8437286df0db237f430786c310c2217c43487c3233220d43d04b0b9d1238c23d0c4f50c4e1e841808b0b0cca5042585cb17160a2d945858f9d28a92c2e36785691d2a423c2c98b0b03ce25aa74acaff16264d4c5ac4dfd8b3e1b8c2ea89391bf93a4e32086cf1d230d947474c2b935204346154e8f93d62d6c65b89bf19d53a361f981609d17079c7904e898a1e10447614e87a6a63a1665c8ffd13d93a0ead195a49d03057c7964e7f9e5e27aa3add4f306b2503c3ad910a9cfb161486244498892151a739c10102f939ae0db957a8f9f16943e748818c822202730c4b3083d395e0dc93269c87155480f4e1f88623982228c4512ad9382630d95349bdb0d8c6f64e058aba3a7a6c4c5591b1137fe135911c9bf712b49a843cd88c20f321d7c43d075d345e2538d1683db1adc0f64df981ba4ac26d3c5a521b101ee01d807a9b431adca6f4d8d8306530a6b0c35129ad0b1e32482c69aaf022c9c2417f83a605fa68ac0d92a91149636485249a271b147d347e18d3e1f82686c6a123f9340e34d8e5699ff158ca144ca78a9e4762643c30f2169306625d93d086430c841e94bc3a80e18d2057c239047a083c0574a7181aa34ca448c0d511212926260840d0a1243bc8ee93cc948f016c90849fb852a54021d7c03f04ea01ea1d1c3a3075e1b9a375c1c90dd61d2a4b0c55707f23de241ec69b10861afc41e86711c3d0ce642c901110420ce4295493ba88a4b9c77d491f8aaa486c35f491d8b2214ac26684432b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f4038836106ca0b5c61986c90d561bc439489a512d213b47bd90f71dee1b0411085b70b2e21844d488111f7a051a394c10d162d1bc61b08c2d05af0c2c355829106d246546f48f3910c2217c26987c30f721d5c8c883292532082616b8209050d196e59e856d16751316262845c865f208c41087c9110e0cba315c39b25ce4b7229bc27d0a6d181e5f18641180918061b08b168b9f058c0868b7e88ef058c2a984768b7b0d94760445195be25f40868b6c88432c244cf810d17e10ac69d08175931e05d44d84265a3d256220bac37312fd049e2f491bc81770e6c3eb87d90f5e218c76b40ad9c5a2f22038c0710d761adc352836106ca049c0ba8601015a377437282650562108405d89af133a181c4c644218d8a10842aa8db4884326544d1862b1fa50ac636286010dca156442288710fae4aac21086f10ad23b0c0af8db5056110863628db525bd09963628ddd04ca2b847988b3125bd09965988b1882eb0d841b281270c0201c435286b70d7602b43628ddd052205d45ab8b1312e62cf45a98aff11be23845758b710aba4a2c378953926ee46d425b82d5035706f48d4417580e21aec1b281270c021a9435b80ad0d8a4f840ba899927ae2fa20bac0710d764f841b281270c021a9435b80ad0d8a05d49eb89e513c2261c945895282eb01c435d8365024e180435286b7015a32c46568b992516296a056c0ad16b2279c6018cb327c21b249eb40ad82ea02b4364882a815b02b44bd85cf13a902b62ac8db480e30d841b28601024e13d437280710a8615a40d581751bba180437180ad16b225ec58d8b090ab2079c21040ad84ca279c60180ad1965099676586c904ca156442288310e52521c6184265933e26c44ea86c90aaa173c42288f51b66405433988830442183c4f78fcd1eae20fa0d5c1ab06c20d94300845083571b141b08365024e1b8c34d81ab0eba210c8f988131ba609943078c2d162e26b4086850506960fac11085bd0bb63102132c36117a106ae0d58b5503561b9427a80710a8615a41b281270cb61a6c36287bd12cd06ae37283650356228437284f500e2150c2b48e9b17fd06ae0938fd280e309940d580710ad2049c362815f117e1a9c84948bf86c20d9437288bf0ab2157447688db185123b61b083650c023a546c2888491b7236cab748bf917e25cc4cc89a711b74d4c97d9460917f1d742aa896f114318acab7426586ca180413288a113ce15544ea48a18ab21574659426586ca1804132882b9d962c22132c1ab06ca0d843008265105626c2132c12703561a6c1b286010d92211441880710ad209945ac948712f509960d5836500e215fc709856902be180409384f50d9240546d988f5044236f413e869b10e24aaca5583051086204c422888310c20d94132898f13aa27bc1d888ed107f16f474342658d3621643b8836527ae09940c790f1012614de17282c283570d94038856906c2180409381ab13ea33945b38c4b1822079c2ac86a108431b2445041ab86ca01c42b4815f06c2049c3628ddd01762114421887110b2220c8f992ab0ee206ac6008bd3133a2c1c88b8bee835706ac1b6832fa8b251520d5d59b25a62c620bac9f516ce304466080ad8d921e82038c0ad09ea1b942a083650822147c1ef84c100e2057c1b08601024e1b7c71881750c1e47742f481ab06020cbc3618861084214dc6e9956f11721d7229bc3650c023b2c1b286010c1e049c27a86e528fe1b246d990470a6e0794a8e8e1d14dd10863e1869b08422d644bd8b090ab214a2210cb3115fe5154589432f86c21b7c27a91dd06ca1804197883f0602057c09388bf08422d5c4bc8b1916ce2c1c0f3836d0d8a34ec9bb4421884233ca45fc3650175108636286a110e24aac21089af28c22672210c6a10d8a21c495593d7185e51845f742b38d9236ca0bac6e506ca104471880ad09ea147c0af83610c02049c36f8f0f0b4a568418088bf1e3205d411082b32a6e195421088db138e36dc4b292d6938f1b14834959b10e21b4495587b728aa0c5c5834421a08e33cc15bcd030f6e0c5c5b24175815a0d9436f84f50822147c3728e310b4a568470981d5117e3c3c96680c30602057c1b08601024e05d419886032a6e09f415b8421208e33cc68187c906be2c24604951d147d236e36289c70d4e36dc46d9040938f41a4422913d0fae2d5c4bc8b19138e2c1a210c403227610844b28db7180e315c6654421a282450c85484211dd505d61a282fd02b6383c5358a7f1c3a05d2570c979166225ea0d5c3df098210440d591dd1d2e0d120bac4511fa6287a056c4f50dca0d94208851f06c21b7c57080c302ea0c5471885a52b420c4c00f916f23aa02b47c44b838b1a0c82158cb8316ee0ac4a554b839706215ca5a8c4a970730445e9904513392cde1b494f2966336dc2ac89670cb625a2570c4f50dca15041b284110a3e1b7c7098ae10d312c3679b8b6295c31694206498f86da0da44c749c783ce51145b249c590ae060ca1749918aaa25ca4b2c75d06da55ba3dec1e729c11e862ae810d1c9d1d76ab5855d0aaa269a2bdccbf0aaa338a228cb6313e237246238cf3181a1ef465e41278f42049c3ae857b09ea11423dec10d1e411e8609387a106ca1ef2228c3650dca114422a8449003a10248f793d31b1d07967428b5e824f1d74372836503ca18043d083610dbe) (q (ReplayFast.packedGroup 6 0x245b1410b916e47fc59b40bba95651846e6836719ca33248bd92648013063405d82e30012042c456861f06c2290a0e0c6ab2579068679492d283271acc1eb8e7d085106361718009060a042c03883650db21b8c96987ad10364aac0c68193034238dc95e86730d4a1aa4663855302c60d6c6f9852d0a620d9c13e856908861c1c7b08cde83431b641b2807102160b8c00480bb031a064c30f8a6a83274b4c3d787d70f6e21ac3da88350ee23bec6e692051166521c1b386a50ad21c1c424418d85c6042c00492d30f6e21ac05d807106ca27248cb8e2d129d02ee08582e3017606340388365139238b400492d30f6a1dc44e8952f194906361b08c1481770d84609800900e202ec0c98365136902ee1b2818d017626d20c6c071198d02ee171810b00124b4c3d692ab060a0d6c1b394611be6206c05d86d90aa609f463586b30e0e15a4411852e8177319c1b08c3b0176190436782e300120c14085807106ca0a4496987b30f5a1ed43db879125561dc44358f99031a278466288a502c64db4534835b032208b41cb925f04f50636171810b00124b4c3d692ab00e20d944f1818d0327058c663418d860a52d4a308bad0406338a05dc2e300120c14364810b00e20d944e4913c815b1a6c6e0400997fe01c408582e306ca41ec05683651c5a00244ca40ad80e20d9483d82e302160d84056400983ce00241cf8eb10fae19d4983400983ce02ec1b386d90b6e00247a8831d0d4a1a9c3da8835290e15a43838c0e8013377c0f380bb05a616ec13983070d8219d418c87b50ee220d40c681931b2a521c2ca81c1095211c4860800903410c1e43088690eda1ebc41a8193060e165423881a08b6f079c05d82d31bbe0a4436190bf10c221a43b68835031a064ca438595038201142548471120249d22bbcb6917b111de3208be285c7042c038836506c21b6485082e308ee2bfc57b8afd0aee2bea29bc707106a14da2bbc1e71fba3b9ca438f97103215a458487dd0d6616da23bcb5500e22d3436c836102160b8c038847703ce180223bc8a50ede1dcc3b8881310721f6c7ee8b0f07360d9c1b4853715ce3e5423b45378ad2521a171c36512ed0b5e332872e857f073ca8a428381b64a0a122ce7302f6075479f410b82160b5c35d807106ca42842de83610506091459e8b0f12de191c0f391590a6d0a0e8508b11169225c458f8a1903ce187c49d8537169d091608582d70d7601c41b290a106c216f437286d90dc613b415f8969113a25ac4b9889b128a15dc8cb897b10c221a4435865b1022207441a80ed02ce1c541f5804b07de0fcc088896d0e9e1c44122852b24461642122c5690ad61c1c381883706ce19541748283048a0b8a15fc10b00e20d9485085bd0d921b9437181630de22c8450d861f1b661b0c4308811103a1c546bb83eb08ce0fdc2218b2f16a2127c15f8ed88de316f40b1810b00e20d9485083610d921b94371865b22b236cc36188610eda204440e87151aee329c1f5846708862c6c59c8d890126127a32dc10b05ae1aec2de86d90dc6456436188610f8620746bb884b088615a4383870306ce0d7413e86690c761a4c1f18f7288ef2d1c1b6865b08ed191e59d8b0f0aee2d1a16bc10b05ae2bc22cbc6190c8220f2085c361021630b41b0807106ca042c08689a509da1ce461985bd060a1b2437186f10442165c30786c30c8e21822cbc5db1eae17541f589ab0b2e1aa43f046f1821a16f48bb87b710d61bc43614739821616f41b283610e72043461589490c3608b4a0b473986c2042c61647258d52185c35e462b86da18aa323c8110eb9081e30c87251c85042e085810d040e191a38bc6271295191e038836513b5081e1b2810b021a043c0848071139216f418286c909da1bc43618e291b66218411087c310222c8c38a83eb0b7e1ce41f783f3040e20ac748859d028d080e36c8665212e080ca9b42078d860884430869b06ca0a4435488550b2e081c0a388ab0e2e191a415c3650efa27a239cc3650efa232a378c6f106ca26e2378c3650c3e255a2bbc56d1d35042e085836513a114de3618869106a1b647818c830b25042e0388ca50b7a15dc085807106ca272414881630a6e31840f381630f7a0dac30c861f0de245dc3da87af0ee220d43eb8d89285e1ce41cf46f183ce058c3de836b06ce24ec18286d90de21b04352882b1062164c2b48707197d20ae3e1900d06bd1bc60f3830510c221a4435876d0f8620d43ee8d8906be50bc1cf8205034114de0f383050d8638a4430886b04421db43e187dd1b120d7c1cf80930a6d15de2de807106ca15dc3788ca102c6272a378c36518ba01c44e485bd060a1b2408689d70de21b0c6d9886110221c5471483eb044216fc3be89de8de3187c4a9457786ca317403889c90b7a0b5c36c86e3117215dc1b3882b021a261c4eb89e70d7613b438385690a5a207c8f9886322ee1b0c90c82210c1e1bc473f482b8b7a01c41b289c918ba15dc1b388b9060a0b5c36c8ca1173232cc35d87070ad2296c30f86c31c52218411687c3103a32ac1af852f104f09f4411c44305fd15de45c829110b652ac3de87c50f8e1f0c431877110421f5c36186c1073209cc3398cc70a5a14c40de84af0aee209c41792a30efe1d940f58e0514b51ef6a57839a8ebb4ad43be4729845a254a378cf5713c116de737870685af) (ReplayFast.packedGroup 6 0x1dc406386030c0a17f40ad861d04b20c7c9d785d700d6109c0968f5928f60c0434586470a161c2c33091cb0036034400c87510c9a0d2200cc1df0bd60b0c00c85fb083a0adc3a746019dea062482e42b78bd600641618637128618fc3258171137a2b6c6e98ad70c020ada330c06b017e01fc9fb4647809e57d4323461d82b618146fc861d02ae142481786d30dbe0f1a30ec25b0ee2014406385d70c3a17ac9ef860329d617f4302921f09ea250a30ec0c5256117ee001808307623dd47c88f1f1e8612dc1708dd68bd717ac9df8c6d0c3e29ca2f5cc730c3a29f220eceff20da1ddc7ec43b19fd6421c78a87771f1d031e02983d70ee2014403580c7076210a4064841d04bd0ec6029877100a20f5c178434980120b32178c409080a193c7ab411d8716399c1c940c780a6472c1eb80532a7e01ac05f80c5286e10a412c85fd114101460358051041a4edc8e5825b017e457c06387710bfa221c1eb947c818f014410693b704b6457c06385f1110e1ae41f58221023a0bc40798c61164a31cc18083170f6a1edc40b886b2a4a3bec1d8855b18b10bc60358051041a4edc12d91cb017e457c06385fb047a17c444383ff28f904760ad820d275e01448e580df22be031c11b85f104b604b4141811d05e20d221fdcf111fd21ddc841434985220c7c82d8fc70eee3bca178c28305e24174218905685e3014411b8291063e4ebc17884311f921ddc77a42f19f861ddc777411da2be031c2f882f102a204747b742f180a2472c06f81511ed904762188f68818f054406393af023a056c777411d823a031c1a4876f00a2472c8af806b017e083412d88490bd60c7c14193b701060bc479e907901d612ac93b81c511b64182178c11d018e0d240328051275e083412d915f1092410c3b7831f03720bc47c28f77095611bc023883924e90bc60dc808301d652fc93b84ab11710476063834900a2472c106825b063e037c14193af1e0a41cc0a88f8110721dda063c15b00a2472c8af820d04b621249d780df2086031c77980512396457c03580bf041a096c42493b70506037c18f85eb0ede410c1a480c702a2020c08e8f41210a03ac25a927711b622fa08ec08305060834028825b063e472c06f93af023a12d441c88de823b06e493b80eb1ed9031e1a4876f00a2457c106825b1092177418f82f105064ebc3cd83fb0fc610ac3f380c70fde1fc48ef882d02a2183c2ee831f000603ac43a811d1d92071433090c318e51f8e1fd93af02b63bb21fdc20d00a2096c141915f0bba1dbc1a484a7109217ac35c831f276e020c1fd815102b61f8c79d80eb24ee07140e3905f2a5a41aa3f1c4a7037249dc0758f6687f71f9c1fd87eb0b5e4a8c9da829106691e6e0288151063e08f42d7879b00063aec77187f310e91e6e253808307f641347ae81b92b210fee237804708560f2c3f387e307f50d2602891cb02b6230406f8fc70f3601448af820d04b6212411e85d102b6230430786b90442214c1a48301119610ac7e048cb98e638a4592485380d601448e5915f017e083412d88490bd64edc46d479b9182056c7e1476f841a096c18f82f105064ebc3b7892f0522214c0a2879a90a7214c16a8f0920f21ddc0a88f8490a7413c772815110a51e6e7f082d51f751dbe49780b700a2472c8af820d04b621242ee831f01be0a0c9d7829111961e6c46f876f02a208f47a285d101d641bc3f9811c8edf4ebc14180512396037c106825b063e0a4446f915f0bba054418f823d0ba21dbc3bb88751e021fce3f9875e8edf000c7be876f0fcd237e8428f1302a21ddc7c6479b919601ac02891cb22be02fc106825b10920a442f5831f05e20a0c9d793b711b60b54170879b20961ddc0a88f5a9197232c17082d5028a01448e5915f00d602fc106825b109217ac17893b71f72236e19d88a0919705140ad8fca91830834096825a818f071cb028e60801f4bb400780c6917f06e40e2906487cb14e426183e4917345fc2378f089157405c8a6905d1dea06fc45548b395ba0bac62448ab808e061469a466189560b5433048a585d62b6a3a0c4a508ca135c3a0809a91434b2ca3e489d89fa13ec01b489b977e311c1b48c0c910f014411e859d29dd21567ec8fe91d463e6c78f8feb1b723f92429c7771ebd212610688f7047920fe62093ad188d20f625584dc90730a444974831924e56242ec482b80ae08f23edc55720b11ef6a488cb68f1b3634a3880748ee719342d6828d0c6d1dc681285f7006a09723b7cd1d06690ac604791d282eb0ac40ba899e8e9f281c50183f713fd1ce68f792851e1d1c468ca919b1cf11bc60de81c71f45196e25484b7231d191e035804f2a51184e7ef8a230c0308ac1168a928b7b12aca1145bb8e0a545c38345b78b4a5682238c471035116560d481b30ac6513203ac03d00e911c6928817e872f021c1679290860f37ec9c594c4843f190c3208aba831b2c9c5eb8c71149a042e11693450c26230205dc15f0f7901c614685ad043d0026004836513e200241b28071060e06341cb8c0113ba32c466481630db20434a48810b0f5a1ed45d7881b25561dc435d80ba872f00240388cd1072e058c0048c0c872f06341cb810d060e079c004807110a61dbc8f988131fba52445fc4397801232f21aec78d07350c1e0048361188d0b8e36386c915f9080e13e835c831b))) (q (ReplayFast.packedGroup 6 0x1a9c2a6856d23d926462ae899093b338cc2658a4493af1b2444c423186a208c24e5c55d0a9e27624e3d17720264c023c7c3850f1d26362ab855518f522fe1f58738915f32dc74795650aba277a27bc4f71319217612182788fc31ee48ce47cd84fa088489547938a9e13b47c992d28eb713b43c9473f88b618d22dac0a90aca06ba2d8c7dd07a116662b6933a8a4b31cc6308bd50b6a31b45c385b117aa14942da8b8706161a9c4dc8b25021a4af2292cc6117aa16d463687e10a4a16642d8cb0d21f6186c1b9830b0d4e1b0494f886110be1f0c3dc875b233916662b185b50f9a0dcc35392dd1102430c430885f0ad21f0c3dc88571fe6057c13e854309d61cfc2cc85b11c123efc42e919c8b63197c58e452597aa16d43f0830b18da1a9c3e687ef0a4a3194276854f0b611f866368bd50b6a2b8c7048a268b6b063463a4525831a2e1c35586bd0fc22f54292837318e91496630830b0d561f340c68c751b5e319435e886110221c542a785250b6a374a3f0c861103a20443f78c5f18c6153c2768fdd0e2a36cc3f0810707d622fc429c565115d1f8643188610f9a1fbc42988450fc2316c2fe8c4c917f22fc63645778cce03421a0c57716f615dc1a08bc48e5f199c86a84c10e5d15de2bb836916d22e2a0a5c14b23b926d63598e188f1f1ad41a8878e936717ac6368bd518e61b0c43087af164a4d1452549b19362157c2ac8c50936326d42ab89b28b7315f42dc48db8d621994385485390a6236c62949af8b0a03424d5c70d075a16ea4d4c9a908ca118477649a9a28e11bc77849a7870a55f44a9451b8d66161428d479b8f3606c245bcfa9116e267e110899d820e0f421a5c45506950f4680290210bf50ac61b283d0801b0df40068706839312a40e482d32845005e00b82b0818f005c0634349802e0d2244ec0171139228600b88a09333005c52345bb802e16ea4c7c017178521b600b886c8fdb005c3f647fb802e1fea3c7c0170f1d062e00b818a81f3005c07c4783802e1e0a4c6c0172745261e00b94e492ff005c93f4979802e40da4b9c01729a1032e00b80ca92e3005c888496d802e4fda4b5c0171db925a600b939a92cf005c7994965802e52324b0c0172929254e00b9488928b005c73a4943802e512a49dc01728a124be00b9436924f005c7864911802e4432487c0172711241e00b9112920b005c6ad48f7802e352a476c0172775238600b93a681a3005c0684037802e00da46fc5ab121d236e3208c54917f190c55a47e18a9e156c62745b98d662c2a0cfc19f0a8916ce32991e48b6316cc2d885b90fc106360c68721117d232e1cc827d11830b9448a48bf98c231b43f7921718aa31cc2d3885310833f3433990928b8315f471940498ab60fe42e086710ce6210402448819102374245cc51729f122be1b280a907e206c4221911a90eb1694a41448b84fa18da1a5c64b05ad063663085eb18e6005c3e6818d18da2f546328911164a13b42a78875170e1ad41c28e330ad20d44245836106c62ad44dc822f02c604342968df5069521d6355854f09da1fbc35f86bd10c220443c9c73f0b6a1c520c6c18d18c10f4632980a9059506366328c6d17aa06342f58c73164a0c143618e2910c216fc1e8418d8bd6153c27687cd10ea31b45ea864b0fde22e435a86d10f9206344578c710b4a0b5c3328637088609f43c985690e160d9c45f8358915f153c3f78db2831b1774457818c917f0c1459348af8a9e22ba45cc54f09da192c3f788b9108a1b4443087c9117e23048798c1691831fbc8c8827d0f1654cc63848bf8fde1b443e48b8517121ac42d282d70cca18dc221827d0f2615a438583670d7e19d41ac48b98a9e13b43f7859911720c2c70d48b98fde21545c448af8fde4b8a43acc5518c231b43e6887518c922ae4408e24910f54946d391c30f9d21d62a8885307f21fbc7cf87148c7b1694332863c90ab1aa435f48538c8231b2059c0b3120a015c3be4849802e2274a69803682cb005c0b248398ac2500209ec27d02791fce3328ebe8fe3158422a864b1e1e15148d784fd02ed08c61c282308fdf1b245ea47e78c9a1b9a3f1c5a50cca18dc36a8ebe8f3751a40d947938d8e46aa3bbc2211ef51dc681990b10b1a42ba3b7c5550ada22ba3a7c64d0c6d19860af8b368cb7129c20c46478a42117230ec36928be4642302c367246917f6363949283830c0c0e045fb86ca02a432982cc8b8319044b045b38b663f322d1c369073510760de81ea87f7199471a43b1850a1a4c787435780ba4b021a4d4890f1d0b0e1618e772306461a19fc6a90d5628b219dd4f90c750b0e4838e1f1cd109162d1820d0ba9077e232886482432b3483b406b80d60d5a063c08d1bb501ae75a818903063a9200cc15b0bfa180c02880c70ee2175c9d7861d0032037446982fb23960e5414883610036007402785eb028a055c03580cf0976130426381210b2a05dc455885482430d841e086d50c6901ae0ab814506c20a4418f806b292a142c0da83830f26077c2fd83b10782107432d8011048a14841fd8121066a3b1c5c18ea282431cec39b927d104a04842ba858d1f4500660ab815100310ade2f58d808033187400c93af02b6031c3b880510f260cfc301833b063e17f415b82c3224a3bd47b78fc920ba0a7c3bb42c39a9a29242e042b78bae17aa00cc15700a2) (q (ReplayFast.packedGroup 6 0x15c6a7385710499230e6ea88c28cbf09f40af865e992b32543228ad69a3b3c9c22a87a89a070ffc01b4ce98ad219541d84cab8b4a42043a88608993f327c56d4bc78c862b3a5bec66f11792dae5b5837306de2f1a5b5cb6b06da2df2575cf55093d169e2d38aea987f33a46754bb18b56094e1298caa9187300c61f8369176122160288b108ddf1ab437788c311090fa622d83e899d3190464d4cdf82ea1574520ca4119b74fe41b6836f16d9332e1478d0899931df432489430675331634e8f7e998717c431b4cb18cd21c22656c6b30cd24de25fac6c70d922fd2655c4531a1111ce22c847287771b5c1dd94fe99471b246044ca1843e2b4c3228c90993f190c6754c998c96316a575caeb196d324e65583f3191131e61fa83f718f123f647e8c70991f18845884c8d8d562e8a640c9bd0d7d1e0e35b87830c1931fe2f495a098e3169427b4c6fab42182a27bce0b09ee00da635c40d23ae34a2633c439086644a2008c0110b2a0f0a631c0a109cd1476a75851d2975317662e8e2298bf1df44a182fe98bb437c21990e298b74fa431b4c598c6e18e404881648533423476a8299219930766e98a60800700f401d800287db38ec2158e3c85870fb416149a5934a307421e84371c8d3076728843922992c465888e5122c610cc8ab49cd89aa326a4d2d1631c9a10ec8a4455f8ac621f22a8c9a50abe15444cb49a597ba154c4c949a1934a30742a989a09397272c651855313992ca60c68b2898af307c1fc8c28961f19046e944e9a85e13a48cb498593162e7c7fe8af093032c3c4c0855113092cf659e8b9e98ab058c1c042f390c2218c41d82f298a7023c0458eae8eb720443ad495d96863f745a648539fba1c5408388528b4725745608aa303ce168a627c08f01160b2a626d3af1c45312e083822117c126962af8551134930ce2ab86be96ff2dfc991854f198530ae5438555151530969d783b50599306e2ab8bda982f143c3834c1195f6155457f4c0b86d22cdc0c19542980f193c77c950e97f30d940548bc297e708b47d44be5a1f22b125f0d00517b34bc42fd4a839e162c124fec4f1128602024d7c9fd142608ac54145878b0e26ba5ebc6450ab60fcc4204bd3aa4e2a521f1cbc507c527be1b189ee842f19bc10b40078952001a493c96f124d2f163598e7c92df16844b7491d8a9a24725e1c5551cd90a2e145863685e71a741794baf80c649aa436c31110d9091e30d82468293157c0a44ba38aaa1afa012c1d5004903be07794028b7b0b542de47ed89ea1fb220dc45f0835085e3658216853b06f414e4007837a001a5ccc43d2a9923d636488f4972f1924a1d46ed8c9a1bb25c8d14d22ae10ac8b14b8f884a4faa1eec3dd291d2e2e5d68555173d2e2665c855519b52e1e5cd855517552e165f3854d17d12e0e5cb855517452dfe9918caa96f7302c3088c0496e328f430d8c0490a70fac4294b698aaa299a5b3d46314352d465a9855516812786037919515e1273e0378bb50c222eea2acc5590aaa15744f04559995a15644e74b3180de2cc45174b4f80de2ed430d8a2e897b12f425f811c96932d244e88559195d2d262aa855d13c52cf67fe898a9663185c5dd4b2d86062dd2593c6ab0d522eca590d1771f522dca58fcebd1d4e3adc7f74b1d965a31ec2a88ca295df1aac5774a478aae36da4c6c98d148e322258dd29d167a156c5974ae195c22e442ad8b9895c3155c2aa8b8c8e231c445cc855913051bae25b86ea929b2b842ae894c963301bc9b78b9a949b29341624b138aba04347f143ed87da368c72d84371cc92c467248e4d086a454a587c55f0aa62e3a586cbfd0aae2f82583c221160d2c2e1148a4a90832bdc4204b079ef62e1a57bc67909fd1c462ae8fda8357465443587dd0e2212dc77e81ab27712bae1f98c9095cf18642924ae38f5e43e2564c36510f9264699790390a9e2b224b7c3ff2ae124e6a5d82ff0cd211722edc05700b606ca2ebc99112de156459e4519a2aa287a0f6d1d50a320d3a037d159128217ac2ce81ed0c1e01bc324893905ad01be47785eb0bae1a8c2ce941f0c9e10041ff85db125e01ba20bc57d082d175e2f5860f0b3a175c1108ae295c3293c2af894e929b156c4a641ed83da250256fc5cd114128fe3548cf0930f29ac2aa8a5e92832504525861718dd250630f861514f107b656f85eb03da183c2ce9519046a19442e9946b0d4623bca0f806f006e0cc46d041ed8c1e17ac2ce8adf2a321ae44778235130e014409686510ba60fac110946b0d46507c03780370d2e0c041ff83d703da3dcc32a8569099625040ae8945049a28fc30f8c7492832b848ac810706361eb43da9199102e25042828cbe95c7183c2e995710c7e3434570d2170c3e27d64fa8a5e95bf17ac32485eb0c1e3d5c2ce85d315be48ac02f840495bf17ac3078f571ab223bc2f586a30c1e16742e98f5700be0ffc49786b9006e0914ad092d8947f288c530895902c228fa566c6a30b3e507a53dc1dd0b1129a63648bf0949b3ec41644a498ad252922edc8ef0c1e176c1ff892680df167435c86a311de183ca0f95a100de4b62516c6412965289e5138a2c948f156c6554a2d94ee185c6744a278c22186c53d421d843a18e2208d42d082255da4ffc36324a127d62aa855b14a127be0fd81ac93cf0b1441582c893cb153c2aa8bf293bb) (ReplayFast.packedGroup 6 0x3784068863508ae310a550c36503520abc1e1499799a61c5465f498197ee1c545f6479d82ea088c1b2855f0ca215c48d8860d9bda1fb22b8c59f0efa1a8c4c0870e8447252c3be851d04460d4c4cb422382ea1df41f585511c7a2de41b186490d561a8c2b192e90e1a1af443087af0f86204487c822307d62adc55c8aa1157a45b4083885702be48da111c6ab0d7a21843d790f910d220d43e1860d0aae2b745548571253621dc7f9822325161e72306c60d1582156c5744b798d561af4556886110222dae562871515952ba66e98ad09483467c5a145518d5638f45a186bd10c2204458d877d07d6167c4a586a309fe13ac2a849c5908236ca4cbc2f923d248b471c805312bf0a3c62f4841951e191459a47bb821a3aa46e286bc89d319e46d944798a522bea0bac175167a2bc40bac6ab1296189c3be91e9245a0fac324859f02ea38f435186bd10c221a43e18811106a26f423c831309d228dc76088411b461eec63e8c6113a232fc4e28cae90830d844de83eb0ace0a2c4af91e504fa3fcc65f47bb9ec613fa274c9bd1c7a1aac35e88670fea218440887ff1296189c2ee877d07d62d545928a1f12ee2cd45a184e909aa141438a8189087e456c0134479937a38f435586bd10c220443d7877d07d611e4365899710822f92365ca5f295a255a306cdb921f22b3a23cc69b1c7a1b0c43086cb20821ffc306877d07d62d544bb8a8f166a135423c46cb8d962d544bb8a8f0f762cd251bd2bd21560c145ba49b18ca20b324cbcddb1c8e3912437c1f503fa38622d1c6c9132d05f60b18b4c82eb168c0be835310de05d400486a30e1e20e20bac5a302fa0d4c437877d129619240048c250a3a167c6f283eb122e38f4351828b1c5a0e3413e871718e20c04361886102ea1f0c4088e3b06b228da437c77d129619240048c2507fe167c6f289170d46260c3598e2d006e4fc431382d7090a0b3417e80e1287105d63be86490b46217c8cc8861102205f41f58a4102ea1c544378ba916f22ba20cfc455050a15843d484cb019e067a4c1c455050a03341468037113a350478781012389244e9298d9682fb1df44a5859f0d4605f427a8551a45a47a41898dce88830d04461844109aa2dac64e417d86a61df42d191e902fa167c32480091c5a0c4c132828b04fa0fac4a589171c7a1a8c31386c309ee1adc43080590d321f0c40882cd09d6154497884ff1226260a4c0d22d23d20c4c1c4460d8fde26c46d945ed8c92167c30645a38c92252c2cf86a30e2e168c4c08455050a17b454ac4f5067526063be894b0e2e47a4916851d0b46286417c835307d6192448b8e3d0d46260471c8053113a317c39f85ed29f12606361886110221abc4c04a198d461ac427a894f8afa37d22d1c94b0a3a0d4c17c8e3d0efa0fac50c894f1c720dc406d93c501864b0c361886110d6054440887dd0b45286638b894b0a3a167c3518e1b0d620fec28494f8929f1b0c4308811129e286452f45a38b4605ec54a4a198e2a21bc50c494f92a21c544a74aad845241c254ac91302ea447a4c0c94d108230724afc5050e2a3b044ed81611699168e4af8a950b462ab24afc715154a257c0b08a888aa315444c04e478c8a270c7fe8b349c8b2a3c437896299c713fc6ed8dd3197d2cee3638b3a95ef2bdc4224cdf9be60d7c1858af0998b17bc8e18d28986f15a4299871f0caa34a25fdcc7519c6166c64e4ba990d61f7443087c317522fec7d08c3697975364a5d4b798e2a337c1b9836f09fe2f2c2758daa946f28d438a8a36940f281c36486bf0ce21aac662822b153d281e5bc8aab0d5608ac921421f843e281a720c6a70d8a4b7435f8861140e22643208a009c7b183c4a54a07940e19145294e3b9c8a42a2190c1c7064138d614794ba9bab37545544e3185860632716c28d0515389e5678555158938965028555140522964528a7c9c3f193447e4e1d8b4a1994a9d47e3811e022c05f8f888c7b1f8c1f2863c9c371994a5d4e19922e378260bc6b5182e0d3a702c40d23ae18e2452c8a5188d2a6e3078da7153537f61ff8c068c67236c33286329beb53e43f14de18cd203426efc58712cd376e63e8645158937563228be29b0b1694326860d8d6219946c282d72386183212fc25f14e537462d286650f9e54ea195c6ab06160caa6e6cc970c82339a6c2c66529d654dc6c24dc186be209c6bb4db9953a19145ca4da38d62193433282d71b4647925eec6411729097e3208a54848b192412f851d04891abe504864514a919de3dc86ae84771af435f88610d8e19dc3648bf510762f9c11d8bdc9b4714cc7334da18c1e0b1a645cc8b15b5319e6c28da6978f2f1c66b43ed9c82319c1f6438989ea3caa099c0d10b0e0e240994cc988021762647cc8f031932c687f863a992b05ec0ea81d70e0d322e3228c9a9347160ca18445788ae26863348634932b335c3208c8a843300fc10c4983930626548fc89a28aa315448c889a098b301742cf8917245a47a407c8cc88df71beca6d863498871174a7d8cb087d322741f44253988632520b2c16504a600da39fcc59011e059439f80369b2b132c3d44d858b4a199435887510fc618dc95c91349ab7190c54e4d4b980a190c554465f966e197c8c84cab8d6232aa69dc55517f92f365ff855517d92f265e6855517912fa62ad8be8998f4a94663854f195d)))) (q (q (ReplayFast.packedGroup 6 0x21843d790531ba6181c3de89ea887f097c21f455f97b6382452744e98c8210fea8e894d1ba510863558ba087b70fe45a34251804a3ffc59a83db04a10f7659a83db96aa01245a142698c9a1832129cd8713ba118438a4251804a2d6a10fc02504a209a410f83db04a601bca93951d14190f6e5b2821f84a201bc96e88610d8a09a401283dd21da0f6c10f842087b701bc8768ca107b50f76274806f07ba10fa28ecb3307f22d021eed2dd10c220ec1ee44e980de1a9c5428881150d09a60128ced04a201bc01286c50d4e4b7443087af15a632845ad86bf04d251045864251804a17ac1284441a72e33b21a0d3d915a509460128251068110fe10f86c525ba2184134842121da287a210ca0113ee280c2ad9034881f549c5a343dd91aa2d0c1fc8b3487b754746e98a870ab62a121dad56720810d0610f869b076a1b1496e826910c20f6c876834114350f6e5028a4714010ed65068a772a4e288a134ca6714a6155c720426784c209a2026c1f904c2427c707804d029e27fa132c1f900d90946012825104ca099c5038ca31b650b0e0ad8e0e84cf009413282511ba509964c69567163509460128ca082ef31e464941759a9a35741338d10826355cc7fd41298586056c5c8406b811a02442a240258e2e04c4059806b0ca216740a3922d23d254c416b83d91f6e523c0048025059a4dac84d40258cca504400484f50afa1b5c16688db0a860bf4978802480d702cc38b8e3d0d861674098951902ea01ac66281770d2e04a417e812d27663daa094ce3d02ea02cc38b81310d8601ac0bb86970b3a546466281470fc619441288365059a3edc04f8d290caa15dc09486c310d220d47b585690e3e2fea128ce3d02ea02cc38b81310d8601ac0bb86970b3a546466281470ca204b40048f6b059a4ecc699417790c21f0c328859d028e0fac35c86a301e60f7402c80090e1e110443682cd059621f4182827d25e2159c92b835e80d738f40ba80b30e2e04c42ce814704a20bf407082650d2e50fc06b80c3076a47a41f5831f025a0024387887d0abe56240bb815d066201ac4f986c310ce1fd461b8f73081e278c4dc89c309aa10fa132c59d04c90e361b2855e84a30e3418080b30e2e1c3c71e86c310d220d443088110f8604c4328859d028e48b48f483eb0fc605d435c86a3025a002461282cd058a21f42af8a712b16016413e854b07460f6c1988569186e1084128438d8e2e1674132817482631df438b8649129605d42ce80b31c7a04c41f5838d250e13a2098d22d026113a63618861102213a4671438d87d61ae435186cf1bb6210435786c310c21ebc3e1881109fe13ac3409121071a375455985ed129e147455e4131851e54c2089c131022521b6430881113011e7632a94b08ee3204457b4645994a09f476845eda80a0db413e8bca84a329846188cb313aa079c12844218a0a10841af85ed1ffa270474f89ba8bdb288c4bd818304a115c6430851f8d7a4b7451f44f7a7e220c2035c06b116236ec8a28b1e88c70c3c45a43db89ee00dc34b84250a3d0e0e3139518868b1a6c91342658d463ae2059c77d122e252c32481750ae202cc1b08c250c4e099430681f9198a47a491689170c9204b4118815d00ba03e44a18f731a52529c53d85f1281109960ba894b0166189c35c86490efa0d8461285710b3e245c3518265068a0bd469982cb0706159c05883a3825a05721c1c2f504ca189c1c1812d09ea50240ae85f70be202c4a4d8f7287070e0c487857708b218d21a2c77d02ea0d8432486a3059a118c69980591f6e1b5c38680c3080a03cc69483db07ae21b49628f728167252c3be838d02ea252c05986270d721df48f4922d0d46158c62c81f906c61df40d9805912bd02ce2b8877d245a252c32481750d4602cc38b84df0bda0e3432283a3051e52ec2f88e890689191635c859f0efa245c32486a31d7213d46b08e1310da150c029850b0c8a21d40fe85768c8b245ca6a80e7051e15dca5d45ed82ea159c324859f12961df4916828f0c7652ecac0853507723dca2b8c35102e914763228adc88c70d841668a71078d0e362cf86490c4e48b471a866721360a3c31d4341a96628520d0ca1b1746285a0bace3d03421df41f58175071a0d044a543fb973e163c5d3438d95c22e7c5ca8bad174e2f0496489dd08c6374a1a0c51d0c4e0a2e2cf8cc507f505d60ba856305160d042b88ac8868306843be83eb1c7a2e7c5d68b751b721b2448f428b82ea06842b189170c9238f435183630dce1c343068ae11b72374c5e041a19c7a1aac1a0838d0bda1af44a581a10516361431345ed82ea0d0432881a11c7a37b448b86ab0d7a0a2c2a8c70d195a1acc6ef438d86820e340ba83650ae2157a1c6c1750682158c71e86ab0d7a19440d086a323ca0a2a1a0c1a10d5638f41a0838d1296286431343418d361abc1a0444190c22044520438d9c7a068435586bd051721843e1828a86831af44318a650bfa2952145ca7f147a21dc09e8ff28447146c6ef41a182ea088c3ce865106ca1df41f5894b0a3a1aac71e86bd10ce1fd40d0835309be189c61285ed198a38e41c692f105fa38ec9d983411186110462e82670ee1068671e879d02ea088c32883650b3e1df414589170aa237b435586bd10c220443e1827d07d6260466f8ff31a3e057c1b3899703421c340838aa103e6) (q (ReplayFast.packedGroup 6 0xda4a4e91910656550c10487990ef615e21bfc6ab135a266c8c883691af21c8a0bec2e3130a0dfc4bb86ab0d7a21843e18b17160a197c0be8b368baf39e46748d2a8b571b0c4308e111b661b1c55f45a38d4e1aac31c8db085c70b8c2acc61908f316bc29242f38cca32aa171c66305c616ac179866f0d561c446d942f38b5611e41bf869d0d7a218417989c9108a1b1c36485a31ffa2f9a179c65308aa1a9416b83eb0052156417945ab8b561aac59e45ab86fe11e439086bd146e218476087af22ee08b42df86cb07f5168e36385a288f316ac65f8ffd13e50b8e33186710bae0dfc33d847907d61a941718db28d4b1c341b086530ac220e46c788cd0d0a028c3fd467b8d3a2d0c5788b050d561af4430875b0e422d32338c5ab16c9198e3319527153a4c7c83846638b5618f45b2837f0e420b8c8508db28c7b190c5474639aa4e2a7a306d5110f3a248a2d5c60d25ba21a441a8861103a20443d785ab0b262fcc3654593939225dc5a68b4316aa3f742b68ca70306164a306c5ab06fe13d496e88610f86434c0af885713362c147fe8bec8b571c444c58af10f762e7a2d4d30f1699165e1428f0f0caa50722afd2dd10c21f0c43b8ff30caa09f4840437f8b5e0dfa24dd07117b90dfe24d861b06fe295224dc49b015a088483880ad04422f74867449b966a0dfe1bf80ad0442190457390ce86ff3fe4320837e876b088434d8b4f08821b144014341860a2cb2159c6c5194502b643e89bd076a0d04037849b056602b41bfc37f0d85126e1a0806f004a1ef41ad40adaa3a02b40868a4e85670acc4c943f5821a0c742df8dc2876b19041da951d129a19041da951d068201bc23c83f9068201bc1598a3487b716944b643b589360ed41a0806f07b61904012847907ea063224dc34100de1904820847907f2285a1edc6412082374c1ed847886830d041da849b0682186c2af86ab0d7a21843d78bf3004a1a6c1ad886c8abf2b945ee951c8937126c1da8340893719041a0861b08f20fd46e9951d004a2ca21a2c27d28090d0652a804d004a190424d86110fb6157c41f8957145e29e41a293710cca2a6c1a094eb2a6d157e0128ff8868b29fc46388c50689126e4a6864108f20fe41fa8a290fde1e2a1a2c69b0d8a344c1b791b503c60d1443d82d5096e225a23cc69b117a19c43378f6488af190422b4463aa4e2b4222bc59707ea2df21bfc9bd0d3611e21adc85516b50d3e08680ad815a19bc33d92bc867f2d0428e88fa858716a423142658b56115a11dc2e10dd5087e0358848842f540c1a7404d843e1c340268385004a09441bf8216809b087c19f8665043e013411d8265067e0bd41c388f11bc10996012821f04a2085c1b1804d11ae08ec19f838704ca0b0c6f0433f843e013411d833f0e1a0d6c1c38ebf0c9a44dca53896086b7087c386802504a2085c026823b0c1a0cfc87e83a7070e0604311826111e242cc873905d12c2128c8b382df05221ba4326835b0986131c31c94cd055e198c77a8847008a397a1adc4a322ce0b7c03386e922ca28cc0de91c3299a24dc3a5433f8c1a009410f8251042e08ec026836311ae0b0c4a9870d19590b0e1b181fb1bda027c370951304cf06cc07a944c84cb158c3268ded23ca233434287fa84a71a3c9f7423b809a087c0128251042e1c3413282f512b6199447895151bc1013611d821f0cca0094026825104a60cfc35e8861141229cc3898a1e84a731dc0128ca104a654745da8aad15a5094e6508b5b15de094a026c025043e094410b8563047619a433282c306ce269c0268ca1067e126c2af86bd257a218408387c313de28240af871306b628ea026c623009a0e9c13342c386c61c3413282fb01ae07ec97089fe8477087c01282510c1a256c31e8ca118ee1a94161833f04751a962d28dd12a76547ca6d42c38c46098413383a7058518f610f86b31ccd099e130862304ce489484f42678c46099a24dc49b0d922842306c21f0e1a504224dcb670fc509460378a2115361ac433285a529d618f431b86db205d085e012860d043e085c52280250d4a126ca8e821f042e09441b088eb0f1d126e42a86070cca08b4182849b1b991a9610f821704a20d8401289350f1d085e01282170c1b253412f8db30d9228f210bc87d0c1a08b410b95670d4a2f7438c46a590fa183411690708c1b087c128887d0e1a0094352860d0ee6096c4588e1d15dd1a9645886a520ea2bba458c85520821a6c35e847990c211e434d904110c221b4024904127022cba43ec0250bdb17b45ad486d8a522be242ac641166918361c383610c9a199433488f10c4609844a989611c1e034c1664251804a0944650860d2a3a1fd6a938a088c1b410450f8ca10c191f8e42a8a1c8c1b2a3c11594dc8abf0c0c1828a2484a7537435f822b0d8e2a22128c02514e60094650905316b6301447a822915a5087e01285eb04a6087c128843f2a3a29fa21fc6411939094e10f802519d9087e35386c504a2009410f86af04a6157c5d187e284a7009435786a70d8a30cc36292dd10c213a4587956714b5087e10f843f004a335c648864d25ba21844088935196e094c3068ccc8fc72f7c7048a5089d3156c274443f84a2009421f46af8c821abc12f47bd937a19044e187bb18f917b64f58ffd196d13a63209034887f17b4274843f0d5f38245f145eda5ba) (ReplayFast.packedGroup 6 0x1a7617c85eb0c52429a2acc69d14590cbe1b6856d0ab2058c197476f99c21d6e2aa8cbc8e971d2c52d854f14c51d2e2a68a588e33028c0734711a6822d5237bcc3b0aaa30b2357c2eb151d18f62d781210aaa1abc115863c8d5f38941168c2a8ce319c49378a088ce308ac1178a1e8c872bac26f463d845e285a31ccce50aaa3302229c45307e118865ab8555168916fe61785551879045e1b181f9022d16ae3628a68843b363c10e8c6323dd0cee22a833a8b5333844e68c728b03160406845a38c963c3c22a83928b0b515c537451ba2e6146a2bccb590aaa2d1a2bbc5af135d1476146821e8587023c04582c8842b4ebc8e58053094101c6161830f042a01c2263c1730ce100be00d802f0812520224dc4f5117d124634b88a0889f1ebc3e1866e87f70a3415843939b2a18d2104c02902fa16bc10483fb1ffe0e4c5a743fb889e08221bfc453006d0bf605483650c9615945ec82b10bf640140d7828d028603d417e889f1fe21282104c17d041200a41a985650b5e18a46c0837f1fda115420b870e86ff00a4361886110221ebc0be820901520a441a9845f1dea0dfc2488e5124be16a45f9931d07f50e4e7bd8c4b1b7d0dfe0a881572009082636188610f5e126c325837f08aa082416b85a30726131a104c0290d8621843d7849b0f8616bc11c83530c46360c85981211b6615545ce820916850dfe2d7837f0a49126e321849b0c79146e613854d1851131e8498dd30d922c24a938aaa872700a42d186cf0d9a0e4c1958cdb1746230a248c0a90522117c23183b486ff1b0c430881106fe12443218acb261a2b12248c6c310c238442d58db32a4e2cea231c15902a64012104d52700522abc366817d030216bc2318ba31532082455344639546197c5e943b59ca2244c77a437f9322549c2e3421f8ac64f8c10f425189ea1ce2014c02908c6186c2d7804d1ffe09444fa825f0769008e1b185650c961c346f7802313560dfa231c17d03f200a42d78463200a041c7ff8dbf169d118e014844f8c3616bc7ff8b4f1f7e282210ec64b089e124410e437f83e607ec231836306fe0efa231c64b0aca0d8c38691ad1bde15e41a440238046118a24ac5812915104e2b28363082653fc08a944c8923192c22784bf2b31118e325856506c61c34a0083c1078e46b48d783870922118c01881151996113c4b444918c961c348d691f10af223da19fc453171d04e63258d1c805305f419f8029027207e41eec5650ca623341b1870d235a46cc054900529fe03d423183dd0785118ea2682850e023c3a09cc17d03f204e2207c4c709921c2209cc0290e1a05f419f856506c61244373851d078e118cabe8387027212544d380a18142103a24ac5851e4e2f140bf85e682730d8c38683c70aca47c447b81390b0e2f142f3449182fa0d8c014870d0a3a0f1c19f840f067e05f4014870d08c616bc05084950922146c4d3451d8b5e00a4231870d02fa0cfc2b28363074e1474373855f8c52360228ec64b067d146e28d8bc50a4a1884094446380521c340be833f06c60f0c23180a105f5118e0be8363067e00a438683c1081f054c20943dd9bde1c1c0eb88e1244214f424e402982fa07e40be833f005202a42b294ff259e05f419f80290b5e02a48028291072a0604314815320ba450c77a8151037634d401d8e50872718e42318c8d081e2b1a014c33f02fa008c01481e107ba157c2d286c310c221a441a85be8053008c19f817d0aca0d8c01485ad0b4a2ef435e8861022e059408a81ad02e61aba08bc117268500a6011833f176205f41b185af0a3a00a436592a9072619ea014c02900460cfc5d885af02fa15941b1851d050a199c36582fb0aee19ec0eb8e5d07791b2e05089ff0f46363a014cbbd0d7a21843e1833f0c9605f42b283630a3a115414280cd0f52132c13e84bf0a8a47bc0af83eb0052549c6f98aa88b7f2ef4365899115522a3c408869d0b7d1b2ea9385c713ae1bda2afc6930c96115478790d3032e1e146f343dd82fa07ec0f981e1067e159436592470abe26441ee8db28abf1b0c434883510c2549c2af86f795fe2c247cb8afc8d97192c22a8285019a332c2bb801712ca007c3d487f10a8a401c495467b8c96115414286eb0aee1ea228ec17d0aca1a7436188611022207433d952713220f74294851c8cf71b0c430881d102205f42b2867b0d96157e4eb8ca90abe2e0a33dcaff0cf62c22375c56508aa05c42a246af977a05f4357881d10221a74a9389910a3a16fe12085290b7e2daa365ca8b15262a1c3b78a888d5f18f492385c71b6919ee57d876f15f900a631e8029151a2c0c5a889d68b8f40245a1451d954a2a9c555876f1545126e6ad8bf314110f762d78d4b1ab6157c56e439383ba0e4a19fc6c310c21ebc0268221067e20ec24d86f6867f0f7436188611076013411085af0cc6215428e8b1b1faa53ac70e833e8a3b21542e38fd50c9a54cc28e43dd809a08841ee867b219d1a9601a8df08cf716bc357843e8ce31dcc39f466fa5a6222ca55446388c62d6231cc63915e9198e11c804c8af3192c6f0955c8ab3058c653437fa55225c2195c84f19d2430a171d53329d6369a0bec559130a1aac35e88610f860cac0be81c1021a0b8c6168c0b1d810cae0be82e32a4e2614838822d044e1aac35e88610f860dfa104c6ab0d7a217c3dc88610f86))) (q (ReplayFast.packedGroup 6 0x1a8c2a592f7014e24ea1ddccc703e61674327854b0d4602d400b92f70ede17641c68414816b331c0f98081052202d436a86d308aa1adc30d40b58ede00a45a4836309e21a8c3a240179692331c04082910e1a091c5d8864b08aa02d437591ad235e18d431d93f5002d07ce0f9898684d32e24ab3857884070204367951d288218820f9c1f30ede13c4ab3871083e72f345a482470af61dbc04081f319ba185c96e88610f5e510438841f39692331c123857b0c9e0204148876f0aaa32ec9458b8b0d760cea05ac1fb0d9502c651c85551469020604080b504062d249438e27016216d45bf40819692080c9438e270152194c05883630a96115444e8d8f03e6020497b83f1097e09a497485b3019a18bc1dd42698152363c0588687019a09a4317c28d1c010eee3298455010202a42fd8ded077623b433d45b38d2a1a342d6862f12f20ac21f8c0a91b1e227422a82850ee61a4c34a86870d1a434c1f88979068507ce32983dd0b6623340fd81f30d0e378414246219a762faa30dc5a51529080e10192868b7f06c413e8ecc840716fc3ad82028b7f080c2df8e268b6b1b3c2da45bf910615543678b432a3a261a101ce27040602d42df87210c7116fe5a486430b7e0d942a589370c41080e10186f68b6b171ca8e874a8407389c44186cf04063044a8e8a388407389c4418b490152186c1b2854b0d9e080c2e390cf04421f82101ce2704062d24441861b0d9e22b417e82211fae0d2c5a942039692186c10188ad16b1080e1b292dd0c560db4430886b03c21f0c3ee85b507320b940af8203122922b618286c3115a38a44a6886a91072d2408284f08c37186c3b747e185620d7c13e810707a206c476787d686bf4b4c3d692ab060a0d9415885fb04fa0b941af8df702be07842da464397de1554600461b8dee01bc5a4861b18ee04141048b7e8c3701bc4418ae10c3626340128b1b0442190c7d48e6313ea0da43d6826d0fc1186e441861b13e9220e0378b49020a253c1048b871712419c2eb8bfd11061f0c32f494f96920414037834b16f6556410480bb06d22e1a227c1e1089d22760b984fd21a5190e3218be917bd190e2aa8c1a8a3b19341b282cd271e029428e44f1996e155466b445393ca2e12053c0a70802127a060c0c10b3e03341468dab0802227220ac40112750556890831d06121f748be9303037610542aa815487f70e1ca8a41cb9bc62d8a082c365020a40142da80f503950fc62b2808111da1502082c105022a072e0e5859f1bca245c46383fb006d072e1ff8452820b04141b28565015206c40e589170b3e3794351940101621c3c4c1879b20c6040c7954105815215943288035006600841ff89fd190a190a058c917020a167c6f2891706ca02c480285b501ea0fc4158877d051a340a1f8c9170ba2114c46340b18aca194435180b103f607cc2fd85d107e225fc278410583f20412413d4910f5a206c9558d77104e37ca4a6c2210fba2672465c6d70daa0d9404f95451d5902ee05d810725a61eb43d792ab0fae232c68f40bb8aca02a41b290050362078405d493786da02a449b87d70f5e1f0c9698e71295524dea22930103c20b942da85fb02be26fa411c1010625166635683730b311cf67e294848a5309f4411853088db1a84294446b8ba2100a13fc53d29b5089639e846b08da12bc0448765275607a4112827f2542468a495d3830131249e04390ea92472efc48fc0291769213611c8d4d0b63282c2d88b5d214a2a422d8ca7516ba2b521c6cdfd0049091e1b186a30e1a1d12059c0b3164a183c639806f0a4a2c1c4a540b398e62c945ea83050166088471440b397aa091c63a80b3182a2c940c6884d137231cc0129417071a318463494b90d86041c2d8886a871b2ad45858b248167091c63a818d18e61a8c42689b906c61c343a280b304422c94a0b8bd4848f31cc1238b2518e64b7443087af071a08848bb8bd4871b0e3460a8b25109a26e463992dd10c21ebc0128bd51c6e041c0fc9005156a5104525438d98e64b7443587dd18d226cc52583950dd21c3c42f9199109a26e4639891f156a0e34632856d26a62f5248fd14b17a921364268b24921f15743dd48f79caa4b4a426cc731ffa3182194c6ad06524fcc4264247831a31d43538c6d164a2f541238a4a87eb15741fa48f18442013241fc83f1881235656582eb14c9231e11a8233006d000e0018076842f1a3434a821728e51f2e10887ca918b1a648ea810112e5230e0348089095a4a422bbc57714262c541148ab0917f2b0c7f38b3e8cff022c048849c833f192c0cf466b88860d7c13e82fe868b19fc1a2866a917b43fc17f46eb8dd61fc245ac2ad047122c6061838a913f218442f881d2332183244bd22f18b5087622a80c107e20872445c4a508c24df226cc42b09b112ce93887e9096638541ce487da5e60e2a3c3d5470f0d21ee25f866c90ab132c9d84849a1be12cc872484780de213a41fca7305d62b4a401c1e728a504164b781051005172635183ff0802172449788a0900751ac01b8235124d044e35d892f022600da038c23300e11fee22a8b968fdf0c44703433b89ea0cea224c56108aa112219dc6a30b3e0cea3f1c05f006d1f6e2cf82848f7b13044c747518b4a1d4466147458aca1d123ccc9ed0f322d7a3cec3ff080224ba3ccc10d19711e2e5108623214d) (q (ReplayFast.packedGroup 6 0x49e711803b21a202c487184a9014e11943a091f705220a5471c90ff2199047641b8749100a148426b845f08ca0472072cf4f03c64382053c0b121c6031405f8d53027a029c873843d086e388c86e80dd01a6036c02983d70a16434476a903f0852144c28490e50b1a06f47d78065024e0b5487485f912da0392093c0b121c612a4041871d0e92117c2328521023b470c87040e585a6436c3329232814f04f405890e3018a04741dc85ef21ba029c20680d301b643844d48ed5207e039439b87df0799047609e80b121c603146a990e90956067487281f321ba46f41eb81270bba31fc2f985131f5e01940e3822b21a2035c0708ed5207e020c2c6823b1e9e01749f8811d2b12436c0c082e1284d08ee0c4875909a5047606180bf125e0472115c06521ca43a406180bf05ca08ac76a805901aa24bc81f811d077a436c6b1890d047508ae05890e321d20b5487284ab010656bc80741f3833a439405890e3095610e471180d301b63b5481f846f01ca16349d4419d8a1604f605890e318ba437c06e80d301b601a4253842b0862434476a903f21ba439c041819d0e6e4a8c0d290e905aa4c4414e813c834b037486880690162438c25380db207e034c76a819d0e6e1f7c95d92a300a606940f9888f21c107ce06e90d101b640fc0698ed5010618c486682cf262206e40e6c1451f5d069605890e308be119487083d90c62101c86685d1205242320cec05301ca03a622f84651f664382072cd2f02a23d3a058c0e501b2037c8688ed51c4600ec07494f700ee365c8468dff0162069447940b1816243a407290d101be388c06c8ed501d2365c0e68dfe81d302c487480df1c46038c81f80d91daa039486884cd017e354c395872d25661f7c95180b3033a03a47a7822b21ca09a40f990dd0876439c2f78493081a0f248708469095e111a0f9d1bf07ae0ee402e85ff0bf20bc428481f284d3388c031803b0106437c4798849086a0174af6839721ce436c8668269211a22349e0845f030206148f49119200109a623585d108be22a4148809a8457388c01d850b21be23cc21a805d21ce137c22f888d0136423414882950ba222a486641e38302061480080f5112503fe31890cc81d31cc43bd872d25461cac0318d511aaa06243b28d2f2a1a07ac0f489fb0aae0b9c8668631255a03fc87040b181be388c06c8ed5007602c411588f300ee08ac86f84b501d2439407290d105aa037c711806301b23b5404180e3207e1cac0f18837036e4002115c0e90343142c87240e981ca434416a80df1c46018c06c8ed50076020c071903f096e06f4988883725461dd45d780e91e9e06243b282eb03d103a6071903f037a036476a808301be388c25b80e521a20b5405890dd00c636a4959820311e6068405f8d5300b6144c7d785090a220d348ea80e9006e0f7c8708683052248aa101d4f51c45078e39692a30e5602c486e80e521a20b5406f8e2300c6036476a803b0106038c81f81e32bda20dc86d81b91f5e03ec101846921c214f40bf42038132060488c41e381ca037c06c8ed501c640fc05890dd03c61cb495180c5017e354c25a84b121be43841ef8fa50a7a117c69793b3081a478c7a785171b4e17a40f9d3f11331078e39987ab0e5a4a8c95990d105aa388c0318e39211a1d0c44693c1053e3d3c2348181030a0bb4870900103c603d46d48d3d096e43920d0c0831c4600ec71c8bae8163038c81f80b1033b06f409ec1b921ca04962878fae816302c486f84b501ca434416a865501be388c03180d91daa00ec041931125462ebc06f8e2301b23b54071903f01ca434405f8dff1c72174402f812500661e0c3124125880e1e8c22f80b59a5e3d3a058c0e521a20b5406f8e2301b23b5401d808301c640fc06280bf1aa60f5c8f1850b0a2614248728faf096e06f45d7834d1c7203a48ea87e2814f388c8718c5d087246f486e40819a4a1b9a00bd287198e1c8494380b50162029c05a80170102146c654845316fe0da4356874b05d6483c09e912e814f005c05a8081014e146c654845306d21ab418581251fe62cdc04382811f16171c11787b126524b44900858b096e148c0328748824b005c28d80b501021f0c3eb81250e9502c600b808101621bdc2bd89870cbe1f0409240b1816a4a1c00b8081179202c40d081252616175a05ac0b51715055622a864b050a168c1c987a90d12151425f819d2801029e4c3857b179a029c3078155250e192c00b80810d9e1bdc278914b06da08ac3eb87d510761f0c8cc83450b8505569438455002e02043ed82ff0caa09f437b82eb22960db43eb912f0f8619d4a0240a7979a261c0aa808105d64a1c14887fb014e15ec4e387108343300c2aa8bf0816b02d4037876e816b1dbc05a898682ab005c37b40b58e224a1c22f801701022d240c08229016a505c5e440b584521b3c17580b50d7a1c9433a91210f661e443c4944304f60aa4155892d00761e1a05ac2eb04521b3c430886b0f3e1ebc0aa82aa802f005c94340a781020a4431e81210aaa22fa00bc0a70ede02d4037801701020a4436686cf03e602c42c286a70342549c94d8b69117d07ce053876f016a01bc00b826925ba21843d782030e21029e05a81f30b3a152c5a48cc70d46005c97b836301020a441dd922b014e113449d8dd91c56176a053c08105222d24915859d0c9e) (ReplayFast.packedGroup 6 0xec03080b121c60cd40ef809b21ba438422f909a8107030c06289051daa036c1018e2280c3003c00086970162438c2908061010640042a186e10dca158405f8ed5030a061c81f8f4f01b6038486880d500b6017471c908d059a437414f846f14010356000852100c2020c80080bf1daa061c7a780f7254d02fe000852101064004030818101aa40fc0c18f4f01ee562a041c061030200040618e1280c302fc76a8083207e038486880db1c46029c030887881d3144c7d740838162438c00790e50952020a072c46f2722445205fc0b121c6003c87284a901aa40fc041c58d037a15d4417877f03d5018600080478d221a5c6a98291052a0182007c0b121c6003c86e80471c46525c39587e91a2e02d2023c0b5001e43740698ed5008e02c4871846f1a2e1fac3fc92a30105003e05890e3001e129c05ac50b21bd0186a7c90cc801f000405890e3016a142c28790df1f5e003c7118061252a40fc8ef940f200207dc74b400fa1be000434880a7018a037406d90d1207e06e400782d521d21c040d283c4816b436c05f80c5016a40fc48890d105a6029c285850f21be3ebc0e2800e816b436c05381bb016a388c06e90d105a6142c28790df001e3eba05ac0b121c60186285806121bd020e0698ed501b640fc6978f4f018602640728181030a148400ac2ef2001000605890e3002a437c05a8ed50002437423781f280f7067426b400180f602d476a80b121c6014c074807b01ba434405a8ed50162438c00a90df094e029c000908d2b0a2232000c07b0002354c029850d0a0e1a642e68d0a80f702d476a80b121c6005486f84a70002029c06280c3017e388c08e903f1222434403d8083027a080486e81270ba243840c685890a420c1a0a5c14b0e75080605890e303e713640cec80902974a3c68b413da1a242340ce93091119049e1ec85d1203501ee05f80c50002005486f80b5023a40fc48890d11c463b5405380b121c6117c232846f21c243741ec8127256601ec6d6819c824f117c00080b51daa02c4871846521c211bc86e83d904fe40041f280bf018a005486f811d207e244486884a700d2354c286850f0d323ebc31681bf1b5243a208ece230162018487140ffa00253f487040e5818634bc04c8dfb01c902d605890e30002005486f80d31c46035481f80618a1e13447d740158a16000605890e3018a030c6a990e5095200042c6903f01b624140708e231daa434400a90df00c2020c04ac5110a12052a041c0a70162438c851807a80c3000400a90df0186031405890e321ca163481f89051daa354c23290e10b6e103200ac0c3018a02c487190e50b1a40fc4828ed501b6388c01d80e121a2029c03090e10106117c237801521ba43a41ec909b05aa02549908dff1b5a38e204ad0e308de43748688291053e0a5404a908d219a017c10788a9043e174484589568107018487080c3018a02c4871858d207e241476a808301b6388c03180e121a212a405380b5052a433431890e905aa16f46d285732842203205ac0c3018a02c4871858d207e241476a80db1c46038486884a9014e219439d928f256601ec0ce8d17083e43742ee85d10c49018605890e30b1a40fc06180c5120a3b5425483cf0162438c23280a7088e1f7c9b14001a1ca000486f80b51daa04f481f80db01c2018409390e080c3036c71180e121a2047405890e30952029c00a84d7100e4a8c432829501fd005607090d101b6388c05890e30952029c237863121ba433400a81f30f2d005614a82cf00d20a1c8148201002a42344b98061072e070c0e3900101f63eba09ec08300d202c487180a71242047405890e30952029c10c8e2301ba434416790cd027a20249478631298a438210cc1bd0162438c25480a7018a080c404882909ae117c232846f21c243741ba909a8407029c0f9d2b329e90476874811d21a2038481f8069014e02c487181f3241a20244028203104a19640034203814e4a3caea41f3a07e020c05890e3014e248208ec08300d202c487180a705aa20f44908809207e4acc06d8202816b000486f90e5016a43840698e230162438c87281e3023a43720f1c88b100e1fe41e6411da1c20f3c06a903f037a035c86880690162438c25480a7023a43340308396823b016487080d701a602c4871811d033a0ad445485d1172d06767118e390432423208ec3cf0162438c25480a7266102de31890e8816b02c487184a9014e137406a903f00d202c487184a9014e2024402928f023a255414e4001a1ca000405a90e1016e3b5408ec0d7023902de8728001016a438405b8e2301ba047686882d5059e03fc87440b7816a438405b80b121c612a4053811d0e561cd4412880f07c1047605394f4816b02c487184a9014e04f4404880725661fe495180b521a2035c06e82031da902d605380b121c6354c16982d5059e436c87490cd023a3b54232888d211a083c0f190dd0772017c03d8e2301b6067405a903e83c71be488a85210a4e06044399000833b031405f83d7006e10a48f185f927e101ee6ff807a823b433405890e301a6388c08e90e7075e4c54846411da1d202c487183b9079a4372000c0b121c64394254811d1daa034c06a813d1c4640fc05890e3014e018c404880525660a740008076827b029c05884dd21c5047605890e321ca12a405380830a263ebc03281c70239))))) (q (q (q (ReplayFast.packedGroup 6 0x4ebc76a4007800e4392009c0411e9e062402140078a16437c00190e100823d3c28794c5018e3eba001c00300ba0682001c0071daa000c81f80411e9e0624021801321ba012c06a845f01c2388c479816e80bb000c81f80071daa01047a78189008612e400080150eae4a8c06984e0800f000c81f80b521ca06f405c847f21c6000c81f80b521ca1634041806921be1224243801321ba354c03d818103de0e5402e80150e561d7ca4b882f1c46001c96186e900121e9a05ac069016901ee001903f21ca020c2c681ea80d3000c81f80f1200206dc042807b01de02e423f90e308be004c86e8091000201a406881dd21b60b8405b82d880d310ac2538069284503c603d80ef012200040eb80d080f702e423f90e30026437421584a7000640fc22f90e50b1a01ea077c0b908fe438c00990dd0856129c001903f08be01047a784c3089a439404181bd0b1a07ac26b81810306201480084b31c5e3eba05cc0d521c6000c81f801321ba01047a780b90a16143c86f8faf094e10ac71f80c7a3c2134a05cc003207e0354871801321ba43940de858d010607ac0c084cf1c46525c02e872a810701743ba40038002000c76a8083097211fc2724083a1c6004c86e805d0e56525c0ab8e2280bb004c86e87e924e2345c07790de8007055c04980411e9e000402e81872002000c26080c68007388c00990dd00823d3c86f88f300061cac3f492711c7e02e442483d30249017671180411e9e004c86e804b0002010c25c805d11e64e540b7405d808601047a7801321ba012c60c850b08be439402e809880273edc0098ed480c34e6403b4043a1c601047a7804300c2388c04190e108ca42b40b7873b18ba49f4077c50b002a4392041c0130105018604190e300823d3c0ab903f028a3ebc030804301dd020e87190dd034e388c078808321bd03c60a5911481df119426987670131020e0208f4f0086142c87280150eae4a8c88a809921ba117c029933880c3004c870405d8e7649f400ac0411e9e144c05f401387b201047a78013002a142c28990e51f5e071c1e9875723be4a8c39894f51c46014c0ab903f0dfe34ba009c01321c611ec06a40138026020c711401380ba437c25380411e9e010c1ec80770e561cd43f4880f0832004c0778faf0a1e439403080f1207d01860208f4f0312163403040f187b2437c02e80411e9e010c03b8735101e129c39587e90832004c07781411f5d03be94a91df094e503c1ce900121ca4dcc13f40839f6e3b5402e83d921be129c029840508be01047a78157028a40fc7d78d2f0372020c39b405d87b213340208f4f18ba014c7db8157080a3b5481f814508be34bcaca8fae802b142c00090e5002a0dc402e40158982000400a91c30a4203bc08d90e281df01047a780010952144c7d783210b1a1354072903f1daa065c69940158982000422f847b090a3b540728faf06e20052072c0411e9e00040e383d30eae031c9518d2f207d017671180411e9e00f480080e508be11ec24280151daa3ebc0c3805d013103961ec80010582101420190e300be00942d44065837201047a780eb00ca06240218089000235446aa84d30eae49f48ef92a324821de4697811108be11a486e8053080a50d41e490e5044a1c6a070c0d30e7649f407280e120010396a0781cc81c301047a780e10a1e134c7d740e180823d3c00090e5037a0f4c7d781d312fd035625c800109c1034e0208f4f08be11fc6978ed4817f531c7d740b18a4e4262053c45f08ca101402c8ed480c353d4030873121ca1dec20e40838fd249c420c8013255d018601d94f50e5a1cc4951877b013242b4735845f01fd01763b3940e8083017486e81511c4601040a6903f02763ebc00b8107010601dc395872d24e21f9472b811f002603c403085af267e0ff422f850109be205c8718869232a16a2041c05d21ba000404188f3013746ec87140618c5217ac873405d8136437c0a88e2300ba053409d903f1f5e134426f90e280bb026c86f8e23014e438c02e814d207d0176711848d1daa11ec8708061086a439c25683cf0346388c01d845f00ba1fac9518099030206146e59000814f026c86f814d207e134409d8fae813701746a993ed0136562407b80a70b3a382a053c3d718d5026e02e83d7080a4fb42b29171022a01749f683d7006e25ac02e93ed07ae1014082809b2002354c0a8813b1c463ebc07780a704225682053c73100024234a7b82fb21a1026e02e93ed07ae101432780011aa6023407a803712d6026c81f850b02a2439471181bd023206042b2819903363b54aba86e700761424288842722ea266414c84e707aa1634871409b81ea0654418408388720544711407d853e244a030c3cf095a4cc4a7a404788be100a00ac51318b9003e0e381a08003005476a80d31c46035c868800f21ca011c81f80b121c6029c03090cd00020ad471c807d025e1cd2030c063010e0b3c49040018136000200ac00f21ca011c81f81bd0162438c2c684a9014e020c26b880b0ef607ac05f8f4f008e40fc03080c30302061400a40838162438c237808321b902fe05890e3001e4394023903f0b1a12a405380430312039486e808327220262041c0610162438c062845f08ca426c870404780020314061890501c23b5486880470105026e10d828e8107020c39d80c3018a241476a80db1c46) (q (ReplayFast.packedGroup 6 0x1a45b286a70d8221844088b43166a156c04484ff0d022d548b68869106a1ffc3e18b05046608d410f8977004e13540594027a8a606240c1866b004d02265a18065166a01ee1f980b280ef2d0c0328b350ab601a45b288411b6d01a602c859f00ca009435188eb160a01a436b856309ea1acc2be83890e0e1fcc1b38e9716c21524354844308b601dc50f82350e4a24ec42f867715e101de4bb8b050d922cd402c869b10822a3c640814907d63682034c059160a1b240348da10b3e2d0c0328b350ab6009435188eb1252105c1c4845b0202231c4e2406980b2167c03280250d4613d43598929118a105a032c72108aa01642cf80cd0ac21a8c475821d08020ffc27a893b02724f5435b869922de208a02ccb5500ee2d0c2aa8b5b16c24f1c7cc804910c221a459a8811106a0164083916d0936257202cc06516b62d0c9e38049166a08245b08f9910d220d4430881d102215543258b0513ae2a3c02c805d16c90166004806907d6290427a90d306560164224810106ce49ca032cb5b16c23e64434883510c220744088b43278e012459a855500ca2d9438786c511322a3c004806907d6290427a85a30d0e20e2034cb430aaa0224128859280cb2c5c5a193c700922cd410486bb16c23e64430881d102215540348721169a290436383eb11322a3c044806512ed01de5ad807b1e6e2d0c5ad80490d862cd443088110b4a026c1f58a4109ea0d2c03b409b96862d6c3618869106a21844088049166a155404d8e4307ee13ac39c8a4081372d0c5ad86c310d61f74434883510c220744088049166a2c5c2aa88e711d2004c044897703ce521c4018f0303920e7a044c0430152363c5a6407b96862d6c014806f00921b0c59a807b07d621a441a8b430aaa192ca8d85a516ca020c1288b4c810713b444f407b96862d6c014806f0d8621844088049166a290427a85c10b4a01de2cb8b6480d301a4430807593c21b0a034cb430e422d3427686c700d2005c3868b1716aa1b6436a879f10222074520804307d62a3c44c8b5b0b3e0b1c3be860f04421b0c5e1886b01261f745828cb10886287c6bb82eb22fa0d5415340698dd21b5436b870d16aa005c3908b1712ee079c5a188e711d22d34034831f00de1b0c781886110d221ac3b68811106a1f745208803290e0e7c1f584cd095215bc16984a125aa024c3e88c55031d01a658b897703ce2a0c578406583ce3c0c36183670a6e21a2030c6491c3622e443a405d86c223e43c740598aca45441f88a491e1d010e2768852808315941b280a90b7e0ac201ec64d134100561b68846802717ac009823905f2005441f8ad3188229cc5ad822920e21e2c5da86b90d8638a4277886706020d9c1a3879110b900562f580130ce2005401e8a8f219e1b0c43087af268a352a01ec0130bd600543388239007a2c5c357869c807b004c2f59526802b1fd450f4013914a08e42d8869c801f00244d84007a206463c2f29186800744142f191888003001c872800321ba010c7118013000200548ef8731292e026a003c50b0025000e0208f4f0086388c0318013000e40fc00190e10112000400783b921d212c401e90e30a16144c8728faf002a03ac0e3875724fa424429d892725460b5486d90cd21a20eb417b8291055e077c76a403d800246ec009400f8026001c81f800321c201047a78001001e438c25d803d1f5e016476a850b1832439422f81c7002a03943ab900124b602c202cc48d058100f62898012801f004c07480431c46439c21e80411e9e00f403b872b24e2004c00783d28027001c81f81410086437c00190e100823d3c711803d00c201047a780131f5e03ac00190e121be0f3c2568c5d00ba43941ce87570ff2111a021c00702ae40fa009cfaf002602dc871401388be000c8708007207e000423284611daa437402c8a7122f222440c09001037e01047a780eb21be001c81f800321c2004c3ab927d24b6230c0b6852721ca074448284cb21d20b5416d90d1055e4332009c1bf00820f4c7a7400780823d3c0008007037a010c87180130b1a3b5403290dd00d2117c699818103d61de493e807500f602fa03ac04321c6019486e8069000643841eb80a680d301a47d780750a2601ee02190df00f6051462e407b800643841e7928f0086196c87140758086001c871858d0006438440491d080d301047a780070086438c2c6800321c212bc26d95931011019602180131daa001c871858d000643840f18c4c808701047a7806921ba012c00190e100863ebc0328e230a26437c479806080cb0734021c00321c201047a784d300ea388c032804280eb477c39880411e9e01a486e804b000201cc03b91bb11e501a600381bd00823d3c03480831f5e134c93e91df0ef21cc405a81e9072a48a4711807b00e902d600380831f5e01047a780eb0006438425781bd2371020e9148083200202d4290817e816b144c86f9229010640040f080b5000643849148e2300c6001c25781bd01124c443fc8dfb016f117c26f40b581f6074c04680410002034425f90e905aa0b8416d90d121b643340a1911906c6002c23840839c4601047a7806300d2000c8708007095e06f404485270f1a363493393c327561dd40f4839500f70ba40a190d080d301047a781810312345476a4007a1ca142c00380690026010c62e4069a1ca017600091ce8087) (ReplayFast.packedGroup 6 0x2f604280bc842302141a64207810a403a101c0851bad0806042874c83e702149d541ef810a4c420f5c08525a907a6042825483cf02148d441e3810a48ea0efc5532556206c0b185291be5076671583bc83af110c09b417981be48a42719283180d03b646a8c3481bb32947fe89da81b70764056404180821f041e84099a2ee41c45b7403984f245dc10582dd07024f2c12b401f8d022f0a00ec151003a01fc06d905d01ba4ebc77a8f6f003e1d9439d927d028a134c7e4401fa24a3bd4148829f11b24c4c859401da75e3bd48e59283009e42cc7b7801d22ca078c39d8779028a055c378905d0c021d0c3b281e9264a449200ec039275e0dc48e5801d009e026400f81df22c6055ca5e81a90aca4d0c0eb86e3244214f424f40999ede055c300401f803e00e62859156803f472c1b8914d007200749d78ef50796007c80b81d702f234f4290915d095a11a44958444803f02149d78ef52396007c1b8914d009e3dbc0ef916302ae41741e59283216600e40768145297a3f2422f94bf01320c7c39b913f04b600020f1d27d028a531c7e441df86e2453421580b283bb1adc96c41a78d3634340d386c91601042e1a0818881af33bc5db8a3115e6042c5bb40ab820e010204ec69f0ed1021e801809d0156352406b83c2810b021c49988e9029a0212043c1dd127a021c71e86c2810f0884042c085010e23a46f5890283bb240c43087c31646009c49e41db845204ea0e6c5f104b9038610485af002e0384657934d03be31444ca81da81c303840e693bf009107362d7852501c2077400b820902fa072430c820707ee1b0c33e88fb10c221ac31f883b0f861f742e28221172a2aec1b281cc81c308240ef8b8d232a21845c68b2b01c2293a0efc4790c32005c22b41dd8052077461682090052308c2d78ae70091077601480170412307c62b8caf182619040edc61911f5074e28e809f0b0616020e8c3650ac614742ed821e839b3e845f141c98b5e06fc1488012837f00a40379527024d05b60b68b54836f006c0db41b9a6320b320d1c035034506de01689170339069e36886bf0f6e273c7d49558834719342d681a2834b193411e821303470a3401941a1a30a463421c8e7a833b1b8411e8c4e822702441bf40338c6e131431d402b82a60c44018802b006613e400e87a30d46026c089419b8d461e7456f41998afa1044a5041978b424faa0cac8ef0116023c04681db11b2233a0b4c16916a9063e03786c283171b5c36c832c83130c5c09341879a461b9a0c1c20d105505fe3208bb482df241c2dd416da5a62ffa0b4d17717fd059e08f803682ab0d943f340c1820a03020a6c22d0275052e32085570ec1052641d822d217104f609281071b7e287a09dca6b143e04940838a5f297229f2092ca1f14be005c53e8ffd12ae04f45218149145e46547bd886110d608843e187dd024a2f8409d412594aa0094539825f07f204920a4c017143e29f452f813d1ffa255c53e806f0d8621843d78a1f147a11b48bb82210292009412f4149943e29f403786c310c21ebc51e9177044218fc43587dd148623244568a0900260a844a5877d0e2e0e643ce87510c0904f650f8a7d14be3ff44ab801706c604f4517806f0d8621843d787c3147a11b48bb822103f201340208565141206b414d8ecc827b287c53e8a5f1ffa255c0fc8a5f14fa1aac36088610f860c7c0148a73143e3ff44ab8363029229fc09e8565035a057c42b8a3c827b04f450f4149863e00a45398a1f048e04f63bb8024827728f430e8a088273033c25e41378a9e04da097c5610929049e0138b62800b199c00241258d3e1dc208fc64d1c59047601a83e882371a3437d401186c6004208cc28b1b4d04461b6834481ff1aac811836f044238f439140fb802e1eec65740f79022207402140f58d464cb2078d57311bd03be0c587cf10a903a62cf80cd041e1feca7193151b1d03964598a7e81c31ebc5f940d599e60db462340d39a22031e6c9842f1b2102fe30a80b281730d843f340b782aa067a05ac451063902c6a2785d4814f058c413409b8d463dc2044ca81141e27e41178a2a80eb184c53b8ad704522d7a034c5b1216501962d2848a80970a9418d402791ce23a434d8b43004e2d3436384ed0a9e2c140348b1716aa01d4430886910d61db4408881d108a20d43ee8a4112ba0224032809b009615ac29584a50b21012e0b4816700964a443a9811081370164013806900ea21844088a4107d6368458b8b0506d613bc1748a1e80cb0164013806900ea21844088a4107d61df440e87c310c62c5c2cf864900ca2c145a686a3168623ac03b8b371aee0c04578844311be2b344638cb08113058ca4381e71b1235dc2b5856f07360e7c1b582a30d0501de40f87c51b8101a602c806500d201dc030c70d0d4619943f986b100c101de03480651686009c5a6854f0d8e016428c871700ee091c4e24077960a009c5a6897702c601642cf8649168632c42218d77103e218c361406986c201943868b05004e2d3402c8b4311d62d54034824712ee058c03a88610f1e1f0c40e86b315e2212c64194f280d3009c5a18b3500ea2184408807b148101965b280590b3e19240138b4d16862d540418efa804f0164351807711d601940128b05046a01a45b2859f004e15a41268daf0caa2bc4896893a804f0164032802500ee))) (q (ReplayFast.packedGroup 6 0x1b245f6411b86ca074c1a140ef831e21843d7812717da45dc110802518fa03ae2ac8cb681cf063c430801722d1035ea20813a8173063c43087af00de009411080b88187004400940b9833244e205ac221015f45dc760831c811745dc05a4079962a2bb48fc8b0080d32b2c5fb8ba70c3a30d2015c02b024d01465cf8ac50c3a2fb2015d071173d000e00181fd0d621c34332870507520e947d587f30b4a03bc1a44007824e3034a9089f08007000c003802b144201441c28261002230fc67780d70002092c09d405180d2004438683bf1b02014435980b9036e26aa034c01106c2014611c80688057000c31140078752256c1a881f503fa01e46f0400389be167c32480110e1a33bc2d486271296174c8af819310de000c0034011802200ac3288051015e00cc04540af8c1e0b8c4a0408b805600442cf825106c2194435180c30e2e1df408f822f11f901b643087af02150146008802b00a203d406182310acd014622f818f10ce1e44522838500de0044386802b06c20a441a887bf24e61e3ca0483bf0476022c12181cd00a20b941108279076901867fe8b6c805701b4008806100561c5c8af8e33070a245c2cf864f0d661a8c3139571016238840f6819a80db004403680610e2d0286487871513b501fe562890f12c501b60088061128200ce1108f47021500b62ce81dd2672174a015c0c30022009487f922b1271008e075821080434c4c01940118e1a0fec008401b835e3b840d940118022076401583630e1a006c2b294010a2a008c2a881fb0141006e331801180560d8c061870d005a193408d80110d0a1a346f786fd1fda18d40db833d12fe12e44b08021013e02bc6f640118236193401681d900560d8c061813900da068c00d81f912c2034402680e71a62027c008406d86c615941ee81fb0261006e00d819d119900b601581f900fe00ac1b180c30e1a00b403683c112c2103c11f86851fda069402680e70d4a563410b423f8e0e132c38242178d62488431181a9029e38c208dc02b01861c343268217005a01b41ee89610cd20994382811b0e1101fe03f821783f200aa046c46d004d01fe015870d005a01fc04680c502aa37843428687047d0236015808d014a02a4016807f01861b840738216847f1c0c261803c842f068c11f41a585720132046c02b018602342b2821703520134352805b034908fe1328036842f00ac061808d0aca5134073c9b7009902361b1826729fd00b61b1808d005a006c045819d035d01fe015896112a6027c073802b06c61c341e380c30826053c03f804d015e06ca0ecc231005506561ad917708ed059605682210f5e1a6c422815986b6036e8bb8c04814704840b4402b8056291401482991442021e4f58027121e32da015c2990c52021c01580ad01460a0c35291d72b1a38c2051c4bf27a100ae0438299144200ac314818d0e1a194c05183b70742085c0b282bf178a2582051c087091e00ac1b0865305861e3c01582990146132420691d7237a1acc3aa86dd0f29028e0438299144218a40c6815902c9021e0ec802b0cd2021c05680a311462582051c299144200ac1b080c30e1a0f0c1c2802913960652043c669005619340ec80870e1a0d8410b896101a20f0c38c902b01460e1437e863101b6126480d955127fd085e1b0802d0036067433f41d98e1a0fea043c4bf010d0656056822117ea0a1a043c02b0c9a0a64510836101861c341bd84e711ae0f0c06c878f06ce0b340148221164e0a0435e921304a500ae013829900560634144891f005600a483883251ffa22fa015c02b010e0e144ec835103b1021e1c289d900de0a64314870d0cc6085c010819507be46f40438498832b06540c64217831a18a414c89d900de10a40cac35102cb0074588402b8cc60e143df82990c520a3c01581650d161a544ec8021085229141d0864b1a124894647959d1c6105961c2870d04ba305a015ca45074206544ec86b5053218a4061870d192a0a3c3258bb102ca38149a495f30fde00ac7184195948a38cc1c282990c5200b4047801b0116024411f80ad0a1e141c0ca83a10932355c10b8d08832b0d440ca42998c52546c14c864d05c50a660618629052b0bcc443428b8e1a1ac483a428784fe36ca140caed169625d4580830b02c652a435e4253a2ee3dec5b941318e1a19344668def1bc2254c38240c38afa1c34140828701861fc4098828104a60a1c33181fb0186229c1b1864d12c2027c0dc81d0850f094c453870d12a6259c384868f13463782129c45904a61fda140c70d0d661c1c1c387f1015a08840988e330052414c3f98b27034f069c13fc35b1ef605fc5c94199908245dc6ea41318d461c342e09411136a0e1c0cc81310ac2091c2dc859d1d3104c6098802483331acca6788d10332384c1f1838882631acc35181310c5a18c43248665071238143e594a08217042c013427b802e36ca001c0030bc2177c87a42698ca230943be40bd9cf234ac25b836f06061f743db872707320e6c7d491eb037a02f212fc77d1a522b3401284011285095e664802484ab063c430806f0d3621146e9945a84a308d46f28024849b1a8c27b423b84761a541c1423b8d2a19440a3822f8d16479438682d71b4632b4240909a810b02141d541ab810a06aa115c085284d08960428322843b02148444219810a16f2109c0852a15) (q (ReplayFast.packedGroup 6 0x367c3828703066623846ae8d9b05be12ac10140798d4628849ef92f30d0e1a2c36d8897071e48d2035c06b2a7a01e465d80e1031e21840008cf50dba1a1c36986db024e33c466e84e90106325c05b8cce80f301ac3518ce680d71a8c510868700021b6c62d806b0c62367c9178d5d0bca10346c9406d8d4622d2035c6a3000201ac35486870db60e4c3d48d990c6a128c43d84c91b36179c6c983cf00da1af43f588610ff2204422583cd0e2a32da036cd93298a0514aad406b8d0e000436d8c5b00d63e644308611024e1c4c0368ac480d7184435488810c2200042b886110db61a1c0008c5b00d601b61568d4d029a049a035c6110db61a1c00086dd0da6049c3898add15764b7405b8acb01062b3a034ce090275018634386db011e024431d40559b363444059955b273a10e46c8405186da4dda020c107008101261b6866e8057167c128818f10be466443087af122e1a8c0048acd0056088411981388057167c12889170efa00941c680c102cd0006000802b004e00340be818f10c21ebc0248caf17fe05a4a488728809300340be818f10c21ebc0138049268a04ea024cbed004e52e4006817d031e21843d7802702764d14760401f96aa03ec4ef40018002007c38b8221004e063c43087af001a02ba000c011003e00341a98717048a0004110804927ba3dec030897c8093007c38b8221004e3dec1828b311c5100e6487898a803f007c3328d290d66386c024952b098200e4351801118ce0a3c10d8094809300e400f8e1b0c9216743518017031e218440880ef051e321c10784eb1f7a176201cc01f001a199401387730072063c12f88610f5e02d201cc6650ee6007c2ce82510d66004400680270c9209346948fab0d4603c41a982e30012387c01b860f060203f47148221015a17641348485001e4bc40ae401f831a003400b801f00de063c430883b102200ac013803907ee4c3448784ff0cfa1714110822d015a0d2c4a84039804e07240c788610f8601bc006801708ae19942d28ac518fa27443a7834b0c8a2fb2015c00d115d007e006817d115d00360248365003e03840158563001a01a401c8b270c6624a201cc01f0c9a00ac034856300d600e40708011001a1acc36088610f5e014402a953300da0884165809f0fd901b60708017034d015632693e30ac618c4146870b0e7e0e2c0ea81cf00a90146326856300d600442a293ef02e21a4c1be86350c76378413e807904a601447a940698afa00aa028c221020e232a024c00d018500e6390802a801b00ac2cf86490072003422a834b19621c5a006c02b003e167c32486b300720094658845900221a8c006909523a900366ac8851046e0c4c02b86990a7214fc0c5800c8073167c0828251004a08cc2be821e8057007c00b802b0072041401281a304b6088408c804900da1b0c3608da10a3219cc1f5919280932fb45ce88e5024d00e6015801f01c2005c34d8bf500a2183c01c887110b2424c40d88170d562c9c58c8ba50086221a01cc01f01c20044620801f01c200e44309195176900e6028860f0056007c070864d002e004401c87d910c646544e78b19174a03dc443403981c22fd400b804900710146015801f01c22fd4008864d002e09ec361886110d61f7401c8c41009301245d2817f01ee2e4a024c7c30f5e0d9402488b701ee2d2a024c27f04423e8460240398f5e03846578c2d17362cfc07588b718f500ae0088013003e00ac3078e3d052a088405f8b611ef62eea015c6c310d61f7443087c30022007c01c8c2d00a200aa01cc6c310d61f7443087c30f5e007c0088039004e01a404c403990c220443d7801f0e2a0fac3be82210215007e024801f020a03bc5d88011122e167c325818f10d61f74433879110c220743d7806f063e060400b86b30dd2009c08d8221196205a48bb8317063a110c22a890117a22aa43408309020e2fdc09b85310ade15ac0b5812524ce0baca21917d007209240f9411b8d46063c430881104ae17644978fd081df063c43087af004e2b1406b8bec803f0124008801f185a039c0c7886b0fba21843d7802717da45dc4cf92d281cf2b140e48cb6803f049c024864b031e21843e187af002e004400f822101de039c5e38bff015605b2073c011002e0124325801f0442063c43587dd10c252e408380c306ca03dc80283d101ce313c4a28c3509d604ba077c64b031e218434d846d17fe211433c801301cf01bc5fc401f831e21843d7806f02d244e40c788610f5e45dc0378d4b062e0d94054801e8093063c43087af002e046c110804901de039c68691770c0d039e57c835b01cd03be110818f10c21ebc34d80ef0172066443640ef922e167c3518221046a08cc093818f10c21ebc09c404981de063c43087af023608840b4806f002e012408f86a30b3e245c0988199046a08cc0138139862e0c04450413184423434013411f831e21843d7806f002e056407391391601046e0778011031e21ac3ee8017004a047c09880e70c7e32844ca835b0c820674a5c8c41126a046c08382e51f6a04e2073c6c901cd06760c78861102219046668193a49202ca098c11f0d9200940c788610f5e1a6c422899506b645dc0988c9082730d942b18cff1d5a06cc0ff8de1014a131a098c0250d3621141ad94b9020e08b4092411f804a2ffc5f1806f00923012077ccaf01de) (ReplayFast.packedGroup 6 0x44a00dc65500c9006618f817d1882006400d80010881006e00d8001063e07040be80190f31006e18f801902fa00045af4019863e05f400d801f00460dbc355813d12622dc413682e906160062011d3b90fb2218c8ca401f80360dbc35586bd109e430c42f886b0f721f741cc82d5096e0dbc48581bd0cba1f4c4168201040e019c193401b803e0c7c0be836f0bba1aac510813d12621af442790c30496217c32b8eb30f7206f410e9207064e49f400d401f8bba1aac510946480370c341ce40198dde0d7419484b70cba06f441681ea8017002c0a2801a8017006400d801f2aa600d40178ff700161b6c369801b0dba1a8c36f8a211b3e34b46b78d9b05aa12ac0ab81511a86008c040403581be473a00fc50b0033006c00c80df04c6006c9d791cb009e056c36d800b0dbe0b3400d86dd0d461b4c6a381871a36055c69c81b32aa900663518629005e006c34386850bce007c21280190c11007e00f80b30db61b743518a21081a364424b85a6805f006c0ad801b0dba1a8c36d80b3005e360401a8d7d007e35d41dc85ef1ae61034285849702ae35fc0bb858d1a7100fe6be80b3007e10ac6b9403f80361b7435186db00a6100c20483d9275e127201ac0df08f900be059801b0dba1a8c36f86d30db600bc6ba842d086235cc6be815102ae051420181871a72349c22f8483008d00be059801b0dba1b7c36986db0992007c6b984371afa05440ab814501be061c69c8d2709c2134c22f8757254634bc9d78d1a803f006c3519540803704ec00d86a3003e002c351801b1a9e01b43148d6e803f007c13b826b0c52357200fc13b0d46006c67d806d00f1006e00586a30dbe1b6c00d8623144248bc6888d6f003e00bc6a682c504e22822017c00b0d461b7c36d820d0089007e35182910472002c6b78d4d0526359200dc6a3005e007c00d8629007d00be017801f00361a8c2fb86031a22366c6cf8063027609c46c08d4d173200d40c1926900b636446908d8b1a5a11bc0e28218807f556c059402f8016007c6b785f7001633f400d8d6d1ad610cc059401f8036002c36e86a30dbe1b6c0178d6d007e083401a8183047235a42508d19003e279a01fc00b005e33f46a28275027500d602f93b6805f015400d8d0f00161b7435186df0db604ec1398cf9041a4edc0c1823900be128467b89e71a0a007ea75846f00de326a00dc0610166006c00586dd0d461b6c035807300c618a46b78d4d04e200fc03e801f1b220ecc20d8035005e53dc2ee84bb001635bc395872d24ba4a8caa5888d1aba348430180d92a9e367c0688d9905aa06d46af40358976002c6b7850b085210342898d9d006a3664378825d095e08946ae407d801635bc13886a30806123422f807d1a4101e63148d1080d705040354073aaa63442035c0e30f0a139c25d85e6803701ac00d406d801609bc1368cfc80b7002c35186df0db6083419b94eb008b279c11c401b8166554c022805b2aa6002c35186850dbe1b6c25d80611a2235bc03182390d4a0a4421485dd0a16144c6ce8d2d038e006c3018d5d04d601b42578d992a9e048c164406d85a207a40f1831f072a0d4a00dc1c7001635bc03186dd0d0e1a1436f86d30db6367c30482d5096e006c0f9808123be0f4a035c05f00161a8c36f86db04721a943a3840b091a06e202dc6a31a02157c0058d6700ab09dc09d40479ae6123468d401f80e6007c063404581a6007e00f82bd1a0d007e21684351a09006e02d93b68017554c005801b06a21a8c15b400b80361454005934926f657cc00586a304724dec00d837b016618a42f580452ab635341db850b1b8e0482005c01f00360bd400586a3016618a42f58d81076e011c2738d9b0b5201540358d110a162e646e38d4d14da2d541168cd880d71b7436d821480ab02cc343868500aa182a023c00b0d0a1b6c397401f8036145400586a30d0a1b6c0148047009a0184314801f0e5e258202acdf92ab5007e00d86a30c5236041db80b305ea033c273815b08c6556c00f850b1b8d011e00d8029008e002c3518687044248c4a9d865500c2213c02a8aed06e62c02030c6a30bd5015601486a3253641c45b9404780361454023800b05ea015467980290d4633b202ac6850da6088a023c01b0d4608e402385b11a8e0e9c679801b0516002a023c6a3000200a42208bb900ea41c45af40459b0235f421e8d0080370114023936b0db61b7c62992f32be6050c97e82bb0035011e97983530d4608e46a385b10aee0224000839100ea0dbc6b84045a5e20c7c00586a302864bf4469801b0166554c2f58d431b36556c6c0860306660cdc6cf8d8b1a5a12ac170820280371a8c0098291016618a42f58d9b1a42344421c8b991b2205d4023891280171a8c31186a3144201546c083b71a860e9c6c581bb00d633bc34386d30db601e4148801b019e54543368c5b0f52367c917800b00da35746908d4d00ce17940228d9307be018432b8cf280c30b8406792750402117c417845d0a4215fc69f8d9c803701540358079052236041db8d43074e362c0dd80610dba1a1c34286df0da61b6c4b084a3047e316c239922f001601b46ae8d210036353403382dd008a05ec0f78d372546061404b40798d46213202ac0610d461a143698a2126d64bcc9ef8d81025a34b403c816f1a86023c06588d300a9023e18f86850da6)))) (q (q (ReplayFast.packedGroup 6 0x4324806f0efa1d441f592350b1e0d9c65f8e03195d003e324891700360014566837b09ce03640078033016e1df43a8879d00da02d205bc01b159a00141bd84e701b2003c05b85ef21fe52ea05bc64900360004566800506f6139c06c800f01d247040198f730d2e1d4405ac01b0002169472c8655031e21ac3ee8351246a0d9c42380e507323122055d22b071900ce00d8acd0c9200141bd84e701b2003c0bc86b9027600043a8833b1c72470487f94bb243a04b42f786971ed5003e48b85a5001e231c2e8833e8037006c09d80b30c3e00ca050c5cb1d3a48ac02b4097802a17b2048c027180a4b7443087c30f5e4a6c03c88f0811b51045694085800200546764067862a0032014c64d25fd0056070806f010a22ac00a806717c5005600a8017031e21843d780670b5e00a447881948053063c0468860802b1b24042818f10c21ebc00080670d36005421f88450ab62ce48bb822d14ad0056042806f1156021403380910d9e153c0068c23005219340c7886b0fba217c8cc88610f8620ec037806726a651149808015022215a40f082e50caa170c3b9822103a202b2048c6c9031e21ac3ee885f233221843d7806700520a442d7869b18464d4ca229301002a211425b81bd05aa24640f3934506b502160338c7d031e218400085ab0ab232ba033c20900de019c11080270166063c430934707ee1ebc8bb8bec80cf019c01482fd00ce009c00080b30412063c43088110f5e01bc0148291012e0fdc0488149268e25644a48895010a251a04bcc2d17da00040138209031e21843d7806f00520a448bb9345044e298445d802280cf009c104806f0b5e18a41a8814d216500be1b1856500cd00a604b802f0052063c43087af0ce22aa48bb8026813315040064097837e00ba04ac69b108a374ca2e409187ea15741a7408f800200340c788630d3617f412a8b1d11ba153cab38a4e810b089c01140819bda1542020c8f50442010203fc4ed0aaa0ce2021c041044245dc3d687b51036205c021407d951e04345624079a2ee4b4c11080aa8017002c6374075801603c2039c00b02a901b6005809480d7002c3f3406980164ba2033c00b2801019600594f880c7002c7f640618016507a02fc00b01e5016e0058eb880af002c49d405580164792029c00b0d3100e600586e70dea1a6200ec00b0d26124200dc01b001a00743be83eb1c7a163c5cf8039003a38f4059877d07d6006c006858f00aa21a441a885f2332218440e8caf024e246c02981c08073007471e877d07d6006c006858f0071015600092dd08421af200dc01d0b3e0004012894b019a115400d81051996086c27a800b050a3c942d14039800232fa00dc01d1c7a049c01c800127921af442f919910c220443d780010efa0fac48b80251c7a006c4e889f30142030403f90f90275006e71e8001004a193c4878cbf0e2e006c5f6403980722e7a01dc561001900760708019803a02cc01d801913122bb47fe8b9a807700040c08055185a24245c08b15188a0c0c01d8dbf10c2217c084810f0f5e1f0c40887b91d062f3c8ce887f25ae4a7c16f820b0ad2071c32a80570e2a0fbc0424057801a04d41d88bd7184101560c0800100aa238c5768b5f06de46546f4887f25ae21844358569037a12dc3e187dd27720b54115856d001a158c7618661160101560098001052219341b28e830076218442f886b0f5e1f0c8cc87b90fba2c841cc822105ca0b1413e8d1f16e623fc60486ab017a467443f91fb049e06aa029c56d1b5e15342b694852a223e5c2cd837906ee539c10981f30ffa499c3b18d7b0a5a13cc223403b9df6567a00ec053123e1aac014801d0d8221843d78cb7295a27aa00ec01d0076014c2f58923002200a402792dd10c21f0c2b281f906c6070408381ad02be215c3628d4b04f5013e5dc807520e100ee331801d8166014c00e80290076297430f8086807700a47fe89ea803b014c0148011016600745dc8a77232e21843d7803b03f2401408392d3181100ee059801114ee187c355804d04420904604401d9df62184408803b0016100c0fc804d005202cc2f584df0c5200744d2812902a6142c28885090342475411e805713fe00342b68c89249232ba01dc18105220e5405481f9200a013c2f5862908c6394477a905d007620cc69a405380522d6a00ec15b0039013e0a785eb003b18a400e40478166187c09d4045816600b426f9339110900d6898813a80474b7442f919910c21f0ca308e4b26a600540e182db096e1e92006c047004601146688c3502762e9c02780ed001a03fc5a6400d806a0034669404f99a200d40828025169a0884838861f0165011e0118cd102763334104813f2a3a2d32011c04f199a00d40118cd1031e21843d78105004a08840238b4c80472b2c668818f10c21ebc09d80231699013e027813b045a2d32027cb4d19a2063c43087af008f45dc5fb4045808a33440088cd3169a01a45fb404597ee2d346668cd10022334c0228e3d044217d2022c00b199a167c3248917008a33440088cd325ba4a6c4308221102201343be894b04ae2ec400b83eb0c4e006c0ed8a97157e1e041ed404599a200d40828025044200446698b4d0bea2fda00dd2dd10c21f0c43b801b1fe50106020835e806b00d4668403f87ee02ca01ac0dd169900be2d78012804751045fb401f8ee6) (q (ReplayFast.packedGroup 6 0x52029c01f014e003a014c6b3024e1b5c045802906ce017c3834029809e23da003c0450dca00a400a8033008a08d411086b305fe110c2cf8127004a01fc2a586e50dae1b84003807100de01f40298707125e22c443e8a4c800f45dc3d6881b0d6600442b4870706ce001a008c1370a5e058c008407f8dc201942b2807f014600cc04994bb05fe386c33486470c4e0f9a049c07f0aca028c022827d002a009401981270d66024c03286d7015e0d9c11f8021001e25140588221056a45dc6f587ad02be206c0d48137020e119c3c940b18d661b5c38286650e2d02be0328d1f0f8a47cc409917704421d7400740a380fe028c32080010b3e024c370856500ca049c0228019001e008c00a86ed06da0c1413e8d1f0de61f1c32a882103ae18d203fc00f00ca028c6ee809300361b1c03f40a38aca0082049c0650126028c00c40938aca00842b486d70d661c0c383856500ca152c05880250066049c00780150cd20c144a2804700f61e4c38a8107102a204c057880100ee024c293847481630194056c0ad001d02be37281a90b2a040c080859f00a502b603d901080db01b403e808881570d5c19685d8815313b400740a38ada006a050c6e9002a015c01180bb024d025e7298014812b3f740074091819e031406487bc811b021c046408f8ab601ec2824031810e00ec6658089013200c4a78408d80c60262006c06300be0032045c5210acd00362a1800c8113151c006408788aa0032042c4590019020e0b8800c80fb116c00640718a6a0032037c533001901b627d800c80d313f400640658ac60032031c4f500190186390800c80bf15f4006405b82e6003202cc7af0f8601e2000c00119d5001e000800680af000406a404f8002072a026c0011bc5011e00085a8808b00046454033800230fa016c001193d00ae000889a804f00046e44025800224fa011c001188d00860008c9a803f00044f8401b8002338200cc00119e500560008c0c802700045f740118002274a007c0011979002e0008bbe800b2b6c000c0270002011c009800f00220014082802504424a6c5f64001800a00440078105004a08840008c0f001645da009c1270022001400d818f10c21ebc0078105004a08840009177181e006c0c78861002200143d7800f020a0094110816900de08cc2cf8251122e1934041800d043e15a438f8655225a015a002c013002200040078005002a28840488cec8027004c00680850032001400a8a21180a31041b68e028033004414880050276005466a892517fe30e45aa86172516392c94d8bab040a008a009c00f0ac60054007801106ca00040028a2119da30140938c410a3e0db4315844f10c1004600980110002001400a801916be289c02740198026001400a8ce7003e0064009813b002a1c94945886115c62c0200fc0130022001409d801515da2dcc0448bb30c2e4a6a00cc0190027000400289410a3e21843d787170442004409d812722ee0d048908aa88023000400a80110566063c43087af02761a6c00b8845004e02346a54011800a167c3248011000a1c5c000801f0b3e4c4c64c40118c4e02c2007c00f015a08840098026801f0014313813b0166187c04b859f004e003c00282c712960fac1108001033e147c00688610b1e1ebca06802b0021003e01380050276005400780210c2e27a47fe8cb48043003c0194019802a2b4a007c13b001e08a4009c0af00171edc4358001000a002a008cfa90115003e002813b0e2e2b644b182210e4a01f470b400b808e147a002c00b002a0064010830f0602063c43087af0016169409d800f0c9600140518ccb00261154008800d005a020c0734005801e0014010800b000201bc00a808706220c3c031870f022e08f44fe837b0bf500ce00a8086805b005456b912116bd003e005800f031e21843d7800b002a00b4026822101b60162016c021001600540c78861002e0004159816506ca193418087c30f5e169434d8c050e1e2114034835b001a45dc110802904fa0d6444484ed00650086010802d0012192c2d2805b001a000403086b900a613ac0c7886110221ebc0058015008a1594054879b020e05b47ee889f19710116000885f2332218440e87af002a07943068caf16aa277c086816c805b00842d2800b00b61ae402984eb005a063c43087af014500b632585a5001a00040c7800b002a00b2010c0210b4a016c35c80530b4a1934005800d09d6023c019c001031e00544ca802d913e33b2010c00b001f198c009400b8c92245c00d86b90b4a003c4a582c7016200740cd879d04b2002a00ec6b9008a017c198802c801f006c0078025003a08d400fc001002e063c43087af004a08840cc806f0172025200ec00f004a1744324801b0b4a007405580a1004100760128221122e02cc0c78869106a218440e87af159a169411988c702d2007421293eb023a3dcc221800d0ad204dc2cd8c7c801f006c56685a5001e094400f85ef00e22b3448b80370b92044c9f5401f803e34a2007c01b0002001432486b9001e0cec3a8921d281204b434b8a7b00ca4d742f794ba801f245c00d818f10c21ebc00783010f3a1df41108188801f006c1a8801b0066174411085a500b6003435c805309d60be400780010c9202cc0c788610f5e1d4487f8169246a52ec44f943f0bde039494183ec8067006c2d2805b001a) (ReplayFast.packedGroup 5 0x1400a859f060a0044276816303be1dac3d6804b032100360938027003e003c012863f001a0052013c1270062091c00a81050c7e003c00280190036009c01d8e0d088622f43be83eb0e2a20643db80d68077207c8f980d6804f167c043806705fe332c01383928063049c0118015060a0414018800f000a006403081db062e1ebc8f987d700ee00ec14b957e807700541828031020a001431f801903b60c5c3da8835102e1eb4955881b00c202a400d800f1a3e0d9c38a83eb058e24742b488db0c4d00c6082836d000a00c4150829b00de4c02018d3e7052e271a015c07d032e34a421284230cd9009e10d80428023018c018400d801a029c01d400d8b3e3794a4880a70f5a021c955863b04fa0a346f9815f00da02240348036800700343868015004e0d840128127000619342a882f507860d9c0088ded0f9a4f6a008c00d004e003c09380150022007a013c127002a1b2400b80071bba004e42191f301ae0012006c0150d92001c09392870d4221c495580270d66004c006805f00c6057c04c94ab1b7a0d9c015827d0e0e3dcc36a95330819009e00380ad0041001e00a8027008a049c31f800700aa019400f8011001d001e0108127060a001c18c87b5102e023c0074007800e009c0228033024e0094083803d009a0d9402d403d808a00cc2cf8027007a049c0128945009900f6042803c80b707fc75681b300b6020c70c80a51a521dcc03e803680df1f0468f40278066167c02280250d9e003c27680730f6a205c013806f046201c408381150a060fac0a38075118d01c6013804500e6003c093806f000600cc00a830523e601dc0af80250352027c2a8406f80e61ed440b800f024e18fc013804506ca00cc00a830523e601dc0af859f000e02540838071035a06c40fb81f1262a01ba039c045004e0d940394027801e01140198127003e022c07a80270b9e0052039c127002a0c1400784ed00661b3c18b83190442041c3be83eb00e2057c03b881309fd01c60198045004a18fc038808100fd01c62cf863f00e606b446581f1005201be70c8636802352443d6881b0d920c149eb81810c7e015400880330b3e05841f5862729d9010e031809a80734a1c0228005027608a447a8014805309f400a8127004a1b3c14685510b0e003c011807f005200cc021808c805301fc2c38029001a018c0418099010a0342014c07f060a00a40af8deb00ee0884409875c8053161c2cf8365015600a40688945025607fc099941901f204541898038805302441329357006d004e03f804f024e001c2a580968023152c36b86e105ae1fcc221856900de004409b8012800f01fc003827d0052))) (q (ReplayFast.packedGroup 4 0x3c34f807f000e005402b800d0042156c04e80510f6e1f240f08049001200e2006c015017600d40024007801a0114006801d001e049c00380150046006400d8e8b0021007600680330b3e009401380070c7e00a40168233046a018c566803700fa00ac1eb85d1003a0e4c7b9402d801a00cc0148015024e0c143be83eb0c7e003c3678b131fc6007c08381f9005d00a6006802700360d840108033000e006400786cf00161ab403d8047024e0c0c5898fe3003e041c032801503f20dcc0d981ff1f9e057c2b4885b00c6088404c8fb70ef9009e093800d004e00540108033000e0064007863f00a6006c2b681f900521e4c083802d22ee0884017800b06e61cf2017c77d06c20d4461283a2805b0034010800f0f6a205c0c9402987d6119c3be813704424f92013c015001a001c00c800f001a006c011832f00230024003870f003e01fc035400d802a0034000802d0022049c007803f0d9e0c140b0801f1fc607e47504011801a00b400880190142007c00a8001001e00fc0b081268023003400086cf0c7e049c007802d007e009c0118029003e005418280591fc61f5c083900503c207dc008402982c20052013c63f001a0004093800f005a00fc367805d0e1a00bc1a0804f1fc5004601488c1073d0036013801f001e1b3c093804f001a) (q (ReplayFast.packedGroup 3 0x1c36887b70f92000403c8126800300140008015002e001c093867111e90016003800f0d3e000c00a8017020a1b2400981268007000c00c86c5004204ec00d80050002049c2f5814a800b04ec002865100120d8400780210ab61a7c003800300321b1436887c90f6e049c00680150036394c47a8107044207e46f6801100160dcc2cc80650cdd0046004835107460dc476c400d824e003c00f949100290016093800f0042156c34f80070006006436286d10f6e0014a2080148013049c004804d1692001c04b4009800e008c00480190006005c09380150082049c00b800711ea049c0ed80048013049c01186e90d8a) (ReplayFast.packedGroup 0 0x938015001e000400f86c9000e1e82000c0150d92005c001800f0d3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40496 : (runProg 6 (evenMask 217) (s40496,get4 s40496 0) p40496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7322 u28 28),(R u1 Z4 1)⟩,⟨Z811,(R Z5062 u84 84),Z811,Z811⟩,⟨Z1757,(R (R (R Z5570 u93 93) u112 112) u124 124),Z1757,Z1757⟩,⟨Z2657,(R Z6783 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3881,Z7478,(R (R Z190 u84 84) u100 100)⟩,⟨Z1025,(R Z5193 u90 90),Z1025,Z1025⟩,⟨Z1955,(R Z5716 u106 106),Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4409 u56 56) u93 93) u120 120),Z7622,(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5334 u90 90) u93 93),Z1235,Z1235⟩,⟨(R Z2159 u44 44),(R Z5990 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3257,Z7015,Z3257,Z3257⟩⟩,⟨⟨Z652,Z4955,Z7803,Z652⟩,⟨Z1579,Z5437,Z1579,Z1579⟩,⟨Z2441,(R Z6562 u28 28),Z2441,Z2441⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,Z7377,(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z5086 u84 84) u90 90) u124 124),Z864,Z864⟩,⟨(R Z1791 u43 43),Z5602,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6807,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z288,Z4064,Z7515,Z288⟩,⟨Z1089,(R Z5224 u93 93),Z1089,Z1089⟩,⟨Z1976,(R (R Z5761 u106 106) u112 112),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6912,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4638 u56 56) u120 120),(R Z7690 u28 28),(R (R Z517 u12 12) u43 43)⟩,⟨Z1355,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1355,Z1355⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,⟨Z3328,Z7054,Z3328,Z3328⟩⟩,⟨⟨Z692,Z4980,Z692,Z692⟩,⟨Z1633,(R Z5472 u106 106),Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z7197,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z7416,(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1844 u44 44),(R (R Z5640 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2789 62),Z6834,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u84 84),Z7549,(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5270 u106 106) u112 112),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R (R Z5788 u106 106) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6939,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4726 u56 56) u120 120),(R Z7736 u28 28),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1385,(R (R Z5377 u90 90) u106 106),Z1385,Z1385⟩,⟨(R Z2342 u125 125),Z6327,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,Z7077,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z5006,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R (R Z5507 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2581,Z6737,Z2581,Z2581⟩,⟨Z3589,(R Z7249 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7454,Z88⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5156 u84 84) u106 106),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1925,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1925,Z1925⟩,⟨(R Z2850 u56 56),Z6861,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4287 u90 90) u112 112),(R Z7591 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5314 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3207 126),Z6983,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z602,Z4931,(R Z7760 u28 28),Z602⟩,⟨(R u126 Z1541 126),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6470,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z7122,Z3441,Z3441⟩⟩,⟨⟨Z758,(R Z5037 u112 112),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5536 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,⟨Z3627,Z7277,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,Z7337,(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5576 u93 93),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2661,Z6788,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,Z7489,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5200 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1960,(R Z5732 u112 112),Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4445,Z7641,Z450⟩,⟨(R u57 Z1245 57),(R (R Z5339 u90 90) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6005,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3261 u125 125),Z7021,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z663,Z4960,Z7826,Z663⟩,⟨Z1598,(R (R Z5452 u100 100) u124 124),Z1598,Z1598⟩,⟨(R Z2451 u112 112),Z6579,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3501,Z7160,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,Z7386,(R u65 Z27 65)⟩,⟨Z875,(R (R Z5092 u84 84) u106 106),Z875,Z875⟩,⟨(R Z1814 u100 100),(R (R Z5610 u106 106) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6811,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z293,(R Z4094 u112 112),(R Z7522 u28 28),Z293⟩,⟨(R Z1098 u30 30),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),(R Z5767 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4662 u56 56) u112 112) u120 120),Z7705,(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R (R Z5362 u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6202,Z2313,Z2313⟩,⟨Z3341,Z7059,Z3341,Z3341⟩⟩,⟨⟨Z699,Z4985,Z699,Z699⟩,⟨Z1638,Z5487,Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6718,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,Z7428,(R u1 Z43 1)⟩,⟨Z924,(R (R Z5132 u84 84) u100 100),Z924,Z924⟩,⟨(R Z1895 u53 53),(R (R Z5651 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6841 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7559,(R u71 Z326 71)⟩,⟨Z1126,(R Z5285 u112 112),Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R (R Z5821 u112 112) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6945,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4908 u84 84),(R Z7743 u28 28),(R u76 Z583 76)⟩,⟨Z1390,(R (R Z5390 u90 90) u112 112),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z6377,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,Z7089,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z5013 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5511 u93 93) u106 106),Z1659,Z1659⟩,⟨Z2589,Z6741,Z2589,Z2589⟩,⟨Z3596,(R Z7255 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7463,(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R (R Z5173 u84 84) u112 112),Z974,Z974⟩,⟨Z1931,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1931,Z1931⟩,⟨(R u117 Z2865 117),Z6867,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7596 u28 28),Z387⟩,⟨Z1187,(R Z5319 u90 90),Z1187,Z1187⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5856,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩,⟨⟨Z618,(R Z4939 u90 90),Z7769,Z618⟩,⟨Z1554,(R (R Z5419 u93 93) u100 100),Z1554,Z1554⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨Z3447,(R Z7130 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5042,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1706,(R (R (R Z5544 u93 93) u106 106) u112 112),Z1706,Z1706⟩,⟨Z2642,Z6762,Z2642,Z2642⟩,⟨Z3642,Z7285,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7355 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1766,(R (R Z5586 u93 93) u124 124),Z1766,Z1766⟩,⟨Z2668,Z6794,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3947 u112 112),Z7495,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z5206 u90 90) u124 124),Z1076,Z1076⟩,⟨Z1966,(R (R Z5740 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4504 u56 56) u100 100) u120 120),Z7654,(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5344 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6022,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩,⟨⟨(R Z677 u30 30),(R Z4966 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1604 u87 87),(R Z5457 u112 112),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6622,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3512,Z7172,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7400,(R u65 Z31 65)⟩,⟨Z887,(R (R Z5100 u84 84) u124 124),Z887,Z887⟩,⟨Z1824,(R Z5616 u106 106),Z1824,Z1824⟩,⟨(R u117 Z2761 117),Z6818,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z297,Z4120,(R Z7528 u28 28),Z297⟩,⟨Z1106,Z5241,Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6925,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4681 u56 56) u120 120),Z7713,(R u107 Z535 107)⟩,⟨Z1369,(R Z5367 u90 90),Z1369,Z1369⟩,⟨Z2320,Z6269,Z2320,Z2320⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩,⟨⟨Z703,Z4990,Z703,Z703⟩,⟨Z1642,(R Z5493 u112 112),Z1642,Z1642⟩,⟨Z2561,Z6723,Z2561,Z2561⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7438,(R u65 Z64 65)⟩,⟨Z938,(R (R Z5141 u84 84) u112 112),Z938,Z938⟩,⟨Z1902,(R (R Z5656 u100 100) u112 112),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6846 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4224,(R Z7578 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1135 7),(R Z5297 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,(R (R (R Z5835 u56 56) u120 120) u124 124),Z2032,Z2032⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6954,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4913 u84 84),(R Z7748 u28 28),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u76 Z1426 76),(R (R Z5397 u90 90) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2356 62),(R Z6409 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,Z7100,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,Z6748,Z2602,Z2602⟩,⟨Z3611,Z7260,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7468,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z5178 u84 84),Z982,Z982⟩,⟨Z1940,(R (R Z5700 u100 100) u124 124),Z1940,Z1940⟩,⟨(R u57 Z2939 57),Z6872,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4328,Z7607,(R u1 Z402 1)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R (R Z5324 u56 56) u90 90) u120 120),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u57 Z2093 57),(R (R Z5867 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3234 u64 64),(R Z6995 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z629,(R Z4944 u90 90),Z7777,Z629⟩,⟨Z1565,(R (R Z5424 u93 93) u112 112),Z1565,Z1565⟩,⟨Z2409,(R Z6534 u28 28),Z2409,Z2409⟩,⟨Z3456,Z7138,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1717,(R (R Z5550 u93 93) u106 106),Z1717,Z1717⟩,⟨Z2646,Z6772,Z2646,Z2646⟩,⟨Z3649,Z7295,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7364,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z5080 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R Z5597 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,Z6800,Z2680,Z2680⟩⟩,⟨⟨(R Z269 u8 8),Z4056,Z7503,(R Z269 u8 8)⟩,⟨Z1082,(R Z5215 u112 112),Z1082,Z1082⟩,⟨Z1972,Z5746,Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),Z6899,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4541 u56 56) u120 120),Z7673,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5350 u90 90) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z6058,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,Z7046,Z3322,Z3322⟩⟩,⟨⟨Z683,(R (R Z4972 u93 93) u112 112),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5466 u106 106) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6666,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7183,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7406,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5108 u84 84) u93 93) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R Z5632 u112 112),Z1831,Z1831⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6829 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4146 u84 84),Z7539,(R u7 Z315 7)⟩,⟨Z1114,(R Z5261 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5778 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z6934,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4700 u56 56) u120 120),Z7725,(R u76 Z575 76)⟩,⟨Z1376,(R Z5372 u90 90),Z1376,Z1376⟩,⟨Z2332,(R Z6310 u28 28),Z2332,Z2332⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,Z5498,Z1650,Z1650⟩,⟨Z2572,Z6731,Z2572,Z2572⟩,⟨Z3572,Z7239,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7447 u28 28),(R u65 Z68 65)⟩,⟨Z958,(R (R Z5149 u84 84) u106 106),Z958,Z958⟩,⟨(R u117 Z1911 117),(R Z5662 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2843,Z6851,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z364 71),(R Z4272 u90 90),Z7586,(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5841 u112 112) u124 124),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u126 Z3203 126),Z6966,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4920 u84 84),(R Z7754 u28 28),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1469 u30 30),(R (R Z5402 u90 90) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),Z6425,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z7112,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),Z5030,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R (R Z5531 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6752,Z2611,Z2611⟩,⟨Z3616,Z7270,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3877,Z7473,(R Z164 u8 8)⟩,⟨(R Z992 u28 28),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1950,(R (R Z5710 u106 106) u112 112),Z1950,Z1950⟩,⟨(R u57 Z2943 57),Z6877,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4344 u112 112),Z7616,(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5329 u90 90) u93 93),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5974,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3247,Z7009,Z3247,Z3247⟩⟩,⟨⟨Z647,(R (R Z4950 u90 90) u124 124),Z7785,Z647⟩,⟨Z1572,(R Z5430 u93 93),Z1572,Z1572⟩,⟨(R Z2427 u43 43),(R Z6546 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,Z7146,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z796 76),(R Z5058 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,(R (R Z5564 u93 93) u124 124),Z1729,Z1729⟩,⟨Z2651,Z6779,Z2651,Z2651⟩,⟨Z3663,Z7301,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7325,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5063 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5571 u93 93) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2658,Z6785,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,Z7481,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1034,(R Z5195 u90 90),Z1034,Z1034⟩,⟨Z1956,(R Z5725 u112 112),Z1956,Z1956⟩,⟨(R u57 Z2948 57),Z6887,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7625,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5335 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,(R Z5991 u28 28),Z2161,Z2161⟩,⟨(R Z3258 u125 125),Z7016,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z653,(R Z4956 u106 106),Z7810,Z653⟩,⟨Z1585,(R Z5441 u124 124),Z1585,Z1585⟩,⟨Z2443,(R Z6563 u28 28),Z2443,Z2443⟩,⟨Z3491,Z7156,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3741,Z7378,(R u65 Z24 65)⟩,⟨Z866,(R (R Z5087 u84 84) u90 90),Z866,Z866⟩,⟨(R u107 Z1802 107),(R (R Z5605 u56 56) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6808 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z289,Z4072,Z7516,Z289⟩,⟨Z1092,(R (R Z5225 u93 93) u106 106),Z1092,Z1092⟩,⟨Z1977,(R Z5762 u106 106),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6915,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4640 u56 56) u120 120),(R Z7691 u28 28),(R (R Z518 u12 12) u43 43)⟩,⟨Z1358,(R (R Z5357 u90 90) u100 100),Z1358,Z1358⟩,⟨Z2299,(R Z6130 u28 28),Z2299,Z2299⟩,⟨Z3333,Z7055,Z3333,Z3333⟩⟩,⟨⟨Z693,(R Z4981 u106 106),Z693,Z693⟩,⟨Z1634,(R Z5481 u112 112),Z1634,Z1634⟩,⟨(R u121 Z2542 121),Z6714,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3543,Z7200,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,Z7417,(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z5124 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨Z1871,(R Z5641 u124 124),Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z6837,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),Z7550,(R u71 Z320 71)⟩,⟨Z1123,(R Z5271 u106 106),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5817 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6940,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4904 u84 84),(R Z7739 u28 28),(R u76 Z580 76)⟩,⟨Z1386,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z1386,Z1386⟩,⟨(R Z2344 u125 125),Z6342,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,Z7080,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5009 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R Z5508 u124 124),Z1656,Z1656⟩,⟨Z2582,(R Z6738 u28 28),Z2582,Z2582⟩,⟨Z3591,(R Z7250 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7455,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u87 87),(R (R Z5165 u84 84) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1927,(R Z5681 u100 100),Z1927,Z1927⟩,⟨(R Z2851 u53 53),Z6863,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4289 u90 90),(R Z7592 u28 28),(R u71 Z369 71)⟩,⟨Z1151,(R (R Z5315 u90 90) u100 100),Z1151,Z1151⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5851 u56 56) u112 112) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3208 126),Z6984,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,(R (R Z4934 u56 56) u120 120),(R Z7761 u28 28),Z609⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z6471,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z7123,Z3443,Z3443⟩⟩,⟨⟨Z761,(R (R (R Z5039 u56 56) u112 112) u120 120),Z761,Z761⟩,⟨(R u65 Z1701 65),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6758,Z2623,Z2623⟩,⟨Z3632,Z7278,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z7346,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z5071 u84 84) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,Z6790,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),Z7490,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5201 u90 90) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1961,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z457,(R (R Z4460 u56 56) u120 120),(R Z7645 u28 28),Z457⟩,⟨(R u57 Z1248 57),(R (R Z5340 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6006,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3263 u125 125),Z7022,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z665,(R (R Z4963 u56 56) u120 120),Z7830,Z665⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5453 u100 100),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2458,Z6594,Z2458,Z2458⟩,⟨Z3503,Z7165,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7387,(R u65 Z28 65)⟩,⟨Z877,(R Z5096 u84 84),Z877,Z877⟩,⟨Z1819,(R Z5611 u106 106),Z1819,Z1819⟩,⟨(R u117 Z2748 117),Z6812,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z294,Z4097,(R Z7524 u28 28),Z294⟩,⟨(R Z1102 u30 30),(R Z5234 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5768 u106 106) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6921,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R (R Z4664 u56 56) u112 112) u120 120),Z7706,(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1364 u28 28),(R (R Z5363 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z6206,Z2316,Z2316⟩,⟨Z3351,Z7061,Z3351,Z3351⟩⟩,⟨⟨Z700,Z4986,Z700,Z700⟩,⟨Z1639,(R Z5488 u112 112),Z1639,Z1639⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6719,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,Z7210,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7435,(R u1 Z44 1)⟩,⟨Z926,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z926,Z926⟩,⟨(R Z1897 u53 53),(R Z5652 u124 124),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6842 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4182 u84 84) u124 124),Z7567,(R u71 Z327 71)⟩,⟨Z1127,(R (R Z5289 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R Z5822 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),Z6947,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4909 u84 84) u100 100),(R Z7745 u28 28),(R u76 Z584 76)⟩,⟨Z1391,(R Z5391 u90 90),Z1391,Z1391⟩,⟨Z2348,Z6379,Z2348,Z2348⟩,⟨Z3388,Z7090,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5014 u106 106) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5513 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,Z6742,Z2590,Z2590⟩,⟨Z3606,(R Z7256 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z7465,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),Z976,Z976⟩,⟨Z1933,(R (R Z5692 u100 100) u112 112),Z1933,Z1933⟩,⟨Z2868,Z6868,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7599,(R u1 Z389 1)⟩,⟨Z1193,(R (R Z5320 u90 90) u112 112),Z1193,Z1193⟩,⟨Z2083,(R (R (R Z5860 u56 56) u120 120) u124 124),Z2083,Z2083⟩,⟨Z3231,(R Z6992 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z620,(R (R Z4940 u90 90) u100 100),Z7770,Z620⟩,⟨Z1555,(R Z5420 u93 93),Z1555,Z1555⟩,⟨Z2403,Z6506,Z2403,Z2403⟩,⟨Z3451,(R Z7131 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5044 u56 56) u120 120),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1712,(R (R Z5545 u93 93) u106 106),Z1712,Z1712⟩,⟨Z2643,Z6764,Z2643,Z2643⟩,⟨Z3644,Z7290,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5075 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,(R (R Z5591 u100 100) u112 112),Z1768,Z1768⟩,⟨Z2670,Z6795,Z2670,Z2670⟩⟩,⟨⟨Z247,(R (R Z3963 u56 56) u120 120),Z7496,Z247⟩,⟨Z1077,(R Z5207 u90 90),Z1077,Z1077⟩,⟨Z1968,(R Z5741 u124 124),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4516 u106 106),Z7661,(R Z462 u12 12)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5345 u90 90) u112 112),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6029,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3318,Z7030,Z3318,Z3318⟩⟩,⟨⟨(R Z678 u30 30),(R Z4968 u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5458,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6646,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3517,Z7173,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7401 u28 28),(R u65 Z32 65)⟩,⟨Z897,(R (R Z5102 u84 84) u93 93),Z897,Z897⟩,⟨Z1825,(R Z5625 u112 112),Z1825,Z1825⟩,⟨(R u117 Z2764 117),Z6820,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z298,(R (R Z4128 u84 84) u90 90),(R Z7529 u28 28),Z298⟩,⟨Z1107,(R (R Z5244 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R (R Z5773 u106 106) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6926,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4683 u56 56) u120 120),Z7716,(R u107 Z538 107)⟩,⟨Z1372,(R Z5368 u90 90),Z1372,Z1372⟩,⟨Z2323,Z6270,Z2323,Z2323⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩,⟨⟨Z704,(R Z4991 u100 100),Z704,Z704⟩,⟨Z1643,Z5494,Z1643,Z1643⟩,⟨Z2563,Z6724,Z2563,Z2563⟩,⟨Z3568,Z7221,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7439,(R u65 Z65 65)⟩,⟨Z940,(R Z5142 u84 84),Z940,Z940⟩,⟨(R u117 Z1903 117),(R Z5657 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2818 126),(R Z6847 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4226 u112 112),Z7581,(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R (R Z5836 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u126 Z3200 126),Z6957,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4914 u84 84) u112 112),(R Z7749 u28 28),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5398 u90 90) u112 112),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2358 62),(R Z6410 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3415,Z7101,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5019 u106 106) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R (R Z5519 u93 93) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2607,Z6749,Z2607,Z2607⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7469,Z141⟩,⟨Z983,(R (R (R Z5180 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z1945,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z1945,Z1945⟩,⟨(R u57 Z2940 57),Z6873,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4332 u106 106),Z7612,(R u1 Z405 1)⟩,⟨(R (R Z1207 u8 8) u56 56),(R (R Z5325 u90 90) u124 124),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u57 Z2100 57),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3235 u64 64),(R Z6996 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z632,(R (R Z4945 u90 90) u112 112),Z7780,Z632⟩,⟨Z1566,(R Z5425 u93 93),Z1566,Z1566⟩,⟨Z2411,(R Z6538 u28 28),Z2411,Z2411⟩,⟨Z3458,Z7139,Z3458,Z3458⟩⟩,⟨⟨Z787,(R (R Z5055 u56 56) u120 120),Z787,Z787⟩,⟨Z1723,(R (R Z5559 u93 93) u112 112),Z1723,Z1723⟩,⟨Z2647,Z6773,Z2647,Z2647⟩,⟨Z3651,(R Z7297 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7370,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5598 u106 106),Z1788,Z1788⟩,⟨Z2681,Z6801,Z2681,Z2681⟩⟩,⟨⟨(R Z270 u8 8),(R Z4057 u90 90),Z7506,(R Z270 u8 8)⟩,⟨Z1083,Z5216,Z1083,Z1083⟩,⟨Z1973,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6900,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,(R (R (R Z4577 u56 56) u106 106) u120 120),Z7675,Z493⟩,⟨(R Z1312 u28 28),(R Z5351 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6062 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨Z684,(R (R (R Z4976 u56 56) u93 93) u120 120),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5467 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6682,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7186,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7409,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R (R Z5109 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1834,Z1834⟩,⟨(R (R u117 Z2770 117) u125 125),Z6831,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4149 u84 84) u106 106),Z7540,(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5265 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6935,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z4722 u56 56) u120 120) u124 124),(R Z7733 u28 28),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1378,(R (R Z5374 u90 90) u106 106),Z1378,Z1378⟩,⟨Z2334,Z6313,Z2334,Z2334⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z5001 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R (R Z5500 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2573,Z6732,Z2573,Z2573⟩,⟨Z3574,Z7241,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R Z7448 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5150 u84 84) u106 106) u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u117 Z1914 117),(R (R Z5664 u100 100) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6856,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4276 u90 90) u106 106),(R Z7588 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5842 u112 112),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u126 Z3204 126),(R Z6972 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4921 u90 90),(R Z7756 u28 28),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1470 u30 30),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2365 62),Z6427,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,Z7119,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5033 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R Z5532 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2612,Z6753,Z2612,Z2612⟩,⟨Z3618,Z7273,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3878,Z7474,(R Z165 u12 12)⟩,⟨(R Z996 u28 28),(R Z5186 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1951,(R Z5711 u106 106),Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z6881,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4348,Z7618,(R u65 Z424 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5330 u90 90) u93 93) u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2126 121),Z5978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3254,Z7010,Z3254,Z3254⟩⟩,⟨⟨(R Z649 u93 93),(R Z4951 u90 90),Z7798,(R Z649 u93 93)⟩,⟨Z1574,(R Z5431 u100 100),Z1574,Z1574⟩,⟨(R u107 Z2438 107),(R Z6547 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,Z7147,Z3472,Z3472⟩⟩,⟨⟨Z798,(R (R Z5059 u84 84) u93 93),Z798,Z798⟩,⟨Z1735,(R Z5565 u93 93),Z1735,Z1735⟩,⟨Z2652,Z6780,Z2652,Z2652⟩,⟨Z3665,Z7308,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7326,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5066 u84 84) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2659,Z6786,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z7482,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5197 u90 90),Z1044,Z1044⟩,⟨Z1957,Z5726,Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6888,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R (R (R Z4412 u56 56) u93 93) u120 120),Z7626,Z436⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u44 44),Z5998,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3259 u125 125),Z7017,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z654,Z4958,Z7815,Z654⟩,⟨Z1586,(R Z5449 u100 100),Z1586,Z1586⟩,⟨(R u107 Z2444 107),Z6577,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3498,Z7157,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,Z7383,(R u65 Z25 65)⟩,⟨Z869,(R (R Z5088 u84 84) u93 93),Z869,Z869⟩,⟨(R u107 Z1805 107),(R Z5606 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6809,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z290,(R Z4082 u106 106),Z7517,Z290⟩,⟨Z1095,(R Z5227 u93 93),Z1095,Z1095⟩,⟨(R u7 Z1981 7),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u43 43),(R Z4649 u112 112),(R Z7695 u28 28),(R Z519 u43 43)⟩,⟨Z1361,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1361,Z1361⟩,⟨Z2308,Z6162,Z2308,Z2308⟩,⟨Z3337,Z7056,Z3337,Z3337⟩⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨Z1635,Z5482,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6715,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3545,Z7203,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z7418,(R u1 Z41 1)⟩,⟨Z918,(R (R Z5127 u84 84) u100 100),Z918,Z918⟩,⟨Z1893,Z5642,Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z6839 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7552,(R u71 Z322 71)⟩,⟨Z1124,(R (R (R Z5274 u56 56) u106 106) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R Z5818 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6941,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4905 u84 84) u90 90),(R Z7741 u28 28),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1388,(R (R (R Z5380 u90 90) u106 106) u124 124),Z1388,Z1388⟩,⟨(R Z2345 u125 125),Z6358,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,Z7081,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z5010 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,(R (R Z5509 u93 93) u100 100),Z1657,Z1657⟩,⟨Z2584,Z6739,Z2584,Z2584⟩,⟨Z3593,(R Z7251 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z7456,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R (R Z5169 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨Z1928,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2862 117),Z6864,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4292 u90 90),(R Z7594 u28 28),(R u71 Z370 71)⟩,⟨Z1182,(R Z5316 u90 90),Z1182,Z1182⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5852 u112 112) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u126 Z3209 126),Z6985,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z611,(R Z4937 u90 90),(R Z7766 u28 28),Z611⟩,⟨(R u126 Z1546 126),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6486,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z768,(R (R Z5040 u112 112) u124 124),Z768,Z768⟩,⟨(R u65 Z1703 65),(R (R Z5540 u93 93) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6759,Z2632,Z2632⟩,⟨Z3633,Z7281,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7347,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5072 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2665,Z6791,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3915,(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5203 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R (R Z5736 u112 112) u124 124),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4467,(R Z7646 u28 28),Z459⟩,⟨(R u57 Z1251 57),(R Z5341 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6007,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3294 126),Z7024,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4964 u124 124),Z7846,(R Z675 u30 30)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5454 u106 106),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2463,Z6602,Z2463,Z2463⟩,⟨Z3505,Z7166,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7398,(R u65 Z29 65)⟩,⟨Z879,(R Z5097 u84 84),Z879,Z879⟩,⟨Z1821,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1821,Z1821⟩,⟨(R u117 Z2757 117),Z6813,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z295,(R (R Z4112 u56 56) u120 120),(R Z7525 u28 28),Z295⟩,⟨Z1103,(R Z5237 u106 106),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R (R Z5769 u106 106) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z6922 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4666 u112 112) u124 124),Z7707,(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1366 u28 28),(R Z5365 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2318,Z6226,Z2318,Z2318⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨Z701,(R (R Z4988 u56 56) u120 120),Z701,Z701⟩,⟨Z1640,(R (R (R Z5491 u56 56) u112 112) u120 120),Z1640,Z1640⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6720,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,Z7213,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7436,(R u65 Z62 65)⟩,⟨Z930,(R (R (R Z5136 u84 84) u100 100) u124 124),Z930,Z930⟩,⟨Z1899,(R (R Z5653 u100 100) u106 106),Z1899,Z1899⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6843 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4196,(R Z7568 u28 28),(R u71 Z329 71)⟩,⟨Z1128,(R Z5292 u112 112),Z1128,Z1128⟩,⟨Z2030,(R (R Z5825 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u62 Z3182 62),Z6952,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4910 u84 84),(R Z7746 u28 28),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1392,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1392,Z1392⟩,⟨(R u62 Z2351 62),Z6394,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z7093,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R Z5015 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R (R Z5514 u93 93) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6743,Z2596,Z2596⟩,⟨Z3609,Z7258,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7466,(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R (R (R Z5176 u84 84) u112 112) u124 124),Z977,Z977⟩,⟨Z1934,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1934,Z1934⟩,⟨(R (R Z2876 u87 87) u120 120),Z6869,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4320,Z7605,(R u1 Z392 1)⟩,⟨(R Z1203 u8 8),(R Z5321 u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u57 Z2089 57),(R (R Z5861 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),(R Z6993 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z621,(R Z4941 u90 90),Z7771,Z621⟩,⟨Z1557,(R (R Z5421 u93 93) u106 106),Z1557,Z1557⟩,⟨Z2404,Z6514,Z2404,Z2404⟩,⟨Z3452,(R Z7132 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z782 u8 8),Z5046,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1713,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z1713,Z1713⟩,⟨Z2644,Z6766,Z2644,Z2644⟩,⟨Z3645,Z7293,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R Z7357 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5077 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1771,Z1771⟩,⟨Z2674,(R Z6796 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z267,(R Z4049 u84 84),Z7499,Z267⟩,⟨Z1079,(R Z5212 u106 106),Z1079,Z1079⟩,⟨Z1969,Z5742,Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z6896,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4524,Z7667,(R u76 Z467 76)⟩,⟨Z1296,(R Z5346 u90 90),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6030,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3319,Z7034,Z3319,Z3319⟩⟩,⟨⟨Z679,(R (R Z4969 u93 93) u106 106),Z679,Z679⟩,⟨Z1606,(R (R Z5461 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2480 u44 44) u64 64),Z6653,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3519,Z7181,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7404,(R u65 Z33 65)⟩,⟨Z909,(R (R (R Z5105 u84 84) u93 93) u106 106),Z909,Z909⟩,⟨Z1828,(R (R Z5629 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R u117 Z2766 117) u125 125),Z6822,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4131 u84 84),Z7532,(R u7 Z308 7)⟩,⟨Z1108,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5774 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),Z6932,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4684 u56 56) u120 120),Z7718,(R u76 Z573 76)⟩,⟨Z1373,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1373,Z1373⟩,⟨Z2326,Z6271,Z2326,Z2326⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z4995 u100 100) u112 112),Z705,Z705⟩,⟨Z1646,(R (R Z5496 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2566,Z6725,Z2566,Z2566⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7444 u28 28),(R u65 Z66 65)⟩,⟨Z942,(R (R (R Z5145 u56 56) u84 84) u120 120),Z942,Z942⟩,⟨(R u117 Z1905 117),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2825,Z6849,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4244 u56 56) u120 120),Z7582,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5301 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z5838 u112 112),Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z6961 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4915 u84 84),(R Z7751 u28 28),(R u76 Z589 76)⟩,⟨Z1461,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2360 62),(R Z6411 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,Z7102,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z5020 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1680,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1680,Z1680⟩,⟨Z2608,Z6750,Z2608,Z2608⟩,⟨Z3614,Z7266,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3875,Z7471,(R (R Z162 u8 8) u12 12)⟩,⟨Z986,(R (R Z5181 u84 84) u124 124),Z986,Z986⟩,⟨Z1946,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1946,Z1946⟩,⟨(R u57 Z2941 57),Z6875,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,Z7613,(R u65 Z418 65)⟩,⟨Z1222,(R Z5326 u90 90),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5947,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3244,(R Z6999 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z638,(R Z4946 u90 90),Z7782,Z638⟩,⟨Z1569,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1569,Z1569⟩,⟨(R Z2423 u43 43),(R Z6542 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,Z7143,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z790 76),(R Z5056 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,(R Z5560 u93 93),Z1724,Z1724⟩,⟨Z2648,Z6774,Z2648,Z2648⟩,⟨Z3656,Z7298,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7371,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),Z5600,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2682,Z6804,Z2682,Z2682⟩⟩,⟨⟨(R Z271 u8 8),(R Z4059 u90 90),Z7510,(R Z271 u8 8)⟩,⟨Z1086,(R (R Z5219 u56 56) u120 120),Z1086,Z1086⟩,⟨Z1974,(R (R Z5751 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6901,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4578 u56 56) u106 106) u120 120),Z7676,(R Z514 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5352 u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z6077,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,Z7048,Z3326,Z3326⟩⟩,⟨⟨Z686,(R (R Z4977 u93 93) u124 124),Z686,Z686⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5468 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6702,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z7195,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7412,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1837,(R (R Z5636 u112 112) u124 124),Z1837,Z1837⟩,⟨(R (R u117 Z2771 117) u125 125),Z6832,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4150 u84 84) u106 106),Z7546,(R (R u7 Z317 7) u8 8)⟩,⟨Z1118,Z5267,Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6936 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4723 u56 56) u120 120) u124 124),(R Z7734 u28 28),(R u76 Z577 76)⟩,⟨Z1381,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1381,Z1381⟩,⟨Z2336,Z6322,Z2336,Z2336⟩,⟨Z3376,Z7075,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z5002 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,Z5502,Z1653,Z1653⟩,⟨Z2576,Z6733,Z2576,Z2576⟩,⟨Z3575,Z7242,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7451 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5151 u84 84) u106 106),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1919,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1919,Z1919⟩,⟨(R (R Z2848 u53 53) u56 56),Z6857,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u90 90),(R Z7589 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5844 u56 56) u112 112) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4927 u106 106),(R Z7757 u28 28),(R u76 Z593 76)⟩,⟨(R Z1471 u30 30),(R (R Z5406 u90 90) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2367 62),Z6442,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,Z7120,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R Z5034 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5534 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩,⟨Z3619,Z7275,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3879,Z7476,(R (R Z166 u8 8) u12 12)⟩,⟨Z1023,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z1023,Z1023⟩,⟨Z1952,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1952,Z1952⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4360 u56 56) u120 120),Z7620,(R u65 Z427 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5332 u90 90) u93 93),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,Z7011,Z3255,Z3255⟩⟩,⟨⟨(R Z650 u93 93),(R Z4952 u93 93),Z7801,(R Z650 u93 93)⟩,⟨Z1577,Z5432,Z1577,Z1577⟩,⟨(R u107 Z2439 107),(R Z6550 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3473,Z7151,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z801 76),(R Z5060 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1736,(R (R Z5566 u93 93) u112 112),Z1736,Z1736⟩,⟨Z2655,Z6781,Z2655,Z2655⟩,⟨Z3670,Z7309,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7332,(R u1 Z7 1)⟩,⟨(R u1 Z821 1),(R Z5067 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1761 u100 100),(R (R Z5575 u93 93) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2660,Z6787,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,Z7486,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5198 u90 90) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1959,(R (R Z5729 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4442 u112 112),Z7637,Z440⟩,⟨(R u57 Z1244 57),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6002,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3260 u125 125),Z7020,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z657,(R Z4959 u112 112),Z7825,Z657⟩,⟨Z1589,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1589,Z1589⟩,⟨(R u107 Z2446 107),Z6578,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,Z7385,(R u65 Z26 65)⟩,⟨Z873,(R (R Z5090 u84 84) u100 100),Z873,Z873⟩,⟨(R u107 Z1808 107),(R Z5609 u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6810,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z291,(R Z4084 u106 106),Z7520,Z291⟩,⟨(R Z1097 u30 30),(R (R Z5228 u93 93) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5766 u106 106) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4654 u112 112),Z7699,(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1362 u28 28),(R (R (R Z5361 u90 90) u100 100) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R Z6194 u28 28),Z2310,Z2310⟩,⟨Z3339,(R Z7058 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z4984 u112 112),Z696,Z696⟩,⟨Z1637,(R (R Z5485 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6716,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,Z7427,(R u1 Z42 1)⟩,⟨Z922,(R (R (R Z5128 u84 84) u100 100) u106 106),Z922,Z922⟩,⟨(R Z1894 u53 53),(R (R (R Z5650 u56 56) u120 120) u124 124),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6840 u28 28),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7555,(R u71 Z324 71)⟩,⟨Z1125,(R Z5276 u106 106),Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6944,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z4907 u84 84) u93 93),(R Z7742 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1389,(R (R Z5381 u90 90) u106 106),Z1389,Z1389⟩,⟨(R Z2346 u125 125),(R Z6362 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z5011,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R Z5510 u93 93),Z1658,Z1658⟩,⟨Z2586,Z6740,Z2586,Z2586⟩,⟨Z3595,(R Z7252 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7461,(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z5172 u84 84) u112 112),Z973,Z973⟩,⟨Z1930,(R (R Z5687 u100 100) u112 112),Z1930,Z1930⟩,⟨(R u117 Z2863 117),Z6866,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z386,(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7595 u28 28),Z386⟩,⟨Z1184,(R (R Z5317 u90 90) u106 106),Z1184,Z1184⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5854 u56 56) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6986,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z615,(R (R Z4938 u90 90) u93 93),(R Z7768 u28 28),Z615⟩,⟨Z1553,(R (R Z5417 u90 90) u124 124),Z1553,Z1553⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6494 u28 28),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3446,(R Z7129 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z774,(R Z5041 u112 112),Z774,Z774⟩,⟨(R u65 Z1704 65),(R (R Z5543 u93 93) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z6761,Z2640,Z2640⟩,⟨Z3635,Z7284,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7353 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5073 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1765,Z1765⟩,⟨Z2666,Z6793,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3931,Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1965,(R Z5737 u112 112),Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7650 u28 28),Z460⟩,⟨(R u121 Z1276 121),(R (R Z5342 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6010,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7026,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z676 u30 30),Z4965,Z7848,(R Z676 u30 30)⟩,⟨(R (R Z1603 u87 87) u93 93),Z5456,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2469,Z6610,Z2469,Z2469⟩,⟨Z3506,Z7170,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7399,(R u65 Z30 65)⟩,⟨Z882,(R (R (R Z5099 u56 56) u84 84) u120 120),Z882,Z882⟩,⟨Z1822,(R (R Z5615 u106 106) u124 124),Z1822,Z1822⟩,⟨(R u117 Z2758 117),Z6816,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z296,(R Z4114 u124 124),(R Z7526 u28 28),Z296⟩,⟨Z1105,(R Z5240 u112 112),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6923,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,(R Z4670 u112 112),Z7712,Z531⟩,⟨Z1368,(R (R Z5366 u90 90) u112 112),Z1368,Z1368⟩,⟨Z2319,Z6266,Z2319,Z2319⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨Z702,(R Z4989 u124 124),Z702,Z702⟩,⟨Z1641,(R (R Z5492 u112 112) u124 124),Z1641,Z1641⟩,⟨Z2560,(R Z6721 u28 28),Z2560,Z2560⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,Z7437,(R u65 Z63 65)⟩,⟨Z935,(R (R Z5138 u84 84) u106 106),Z935,Z935⟩,⟨(R u117 Z1900 117),(R Z5655 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2815 126),(R Z6845 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4200 u93 93),Z7572,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2031,(R (R Z5829 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u62 Z3191 62),Z6953,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4911 u84 84) u106 106),(R Z7747 u28 28),(R u76 Z586 76)⟩,⟨Z1393,(R Z5396 u90 90),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6406,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,(R Z7097 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),(R Z5016 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5515 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,Z6746,Z2599,Z2599⟩,⟨Z3610,Z7259,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7467,(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,(R (R Z5177 u84 84) u112 112),Z980,Z980⟩,⟨Z1937,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2938 57),Z6871,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4324 u100 100),Z7606,(R u1 Z398 1)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5322 u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u57 Z2091 57),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3233 u64 64),(R Z6994 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z623,(R (R Z4942 u90 90) u106 106),Z7776,Z623⟩,⟨Z1560,(R Z5423 u93 93),Z1560,Z1560⟩,⟨Z2405,Z6526,Z2405,Z2405⟩,⟨Z3454,(R Z7135 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5050,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1714,(R (R (R Z5549 u93 93) u106 106) u124 124),Z1714,Z1714⟩,⟨Z2645,(R Z6769 u28 28),Z2645,Z2645⟩,⟨Z3647,Z7294,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z7360 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,(R (R Z5596 u100 100) u124 124),Z1777,Z1777⟩,⟨Z2675,Z6799,Z2675,Z2675⟩⟩,⟨⟨(R Z268 u8 8),(R Z4052 u84 84),Z7501,(R Z268 u8 8)⟩,⟨Z1080,Z5214,Z1080,Z1080⟩,⟨Z1971,(R (R Z5744 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4532,Z7668,(R u76 Z477 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6031,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4971 u93 93),Z680,Z680⟩,⟨Z1614,(R Z5465 u106 106),Z1614,Z1614⟩,⟨Z2507,Z6655,Z2507,Z2507⟩,⟨Z3521,Z7182,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7405,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5107 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,Z5631,Z1830,Z1830⟩,⟨(R (R u117 Z2767 117) u125 125),Z6823,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4132 u84 84),Z7533,(R u7 Z314 7)⟩,⟨Z1110,(R Z5258 u106 106),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6933,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4699 u56 56) u120 120),Z7721,(R u76 Z574 76)⟩,⟨Z1375,(R (R Z5371 u90 90) u124 124),Z1375,Z1375⟩,⟨Z2330,Z6286,Z2330,Z2330⟩,⟨Z3372,(R Z7072 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R Z4996 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R Z5497 u124 124),Z1649,Z1649⟩,⟨Z2567,Z6726,Z2567,Z2567⟩,⟨Z3570,Z7232,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨Z943,(R Z5147 u84 84),Z943,Z943⟩,⟨(R u117 Z1909 117),(R (R Z5661 u100 100) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2842,Z6850,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),(R Z4256 u90 90),Z7583,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5302,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u8 8),(R (R (R Z5840 u56 56) u112 112) u120 120),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3202 126),Z6965,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z7752 u28 28),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1464,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1464,Z1464⟩,⟨(R u62 Z2362 62),Z6422,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,Z7111,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z5029 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6751,Z2610,Z2610⟩,⟨Z3615,Z7267,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3876,Z7472,(R (R Z163 u8 8) u12 12)⟩,⟨Z989,(R Z5182 u84 84),Z989,Z989⟩,⟨Z1949,(R Z5709 u106 106),Z1949,Z1949⟩,⟨(R u57 Z2942 57),Z6876,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4342 u112 112),Z7615,(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5327 u90 90) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5954,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3246,Z7003,Z3246,Z3246⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4949 u56 56) u90 90) u120 120),Z7784,(R Z646 u93 93)⟩,⟨Z1571,(R (R Z5429 u93 93) u124 124),Z1571,Z1571⟩,⟨(R Z2426 u43 43),(R Z6545 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5057 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1726,Z1726⟩,⟨Z2649,Z6777,Z2649,Z2649⟩,⟨Z3661,Z7300,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7372,(R u65 Z22 65)⟩,⟨Z859,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z859,Z859⟩,⟨(R Z1790 u43 43),(R Z5601 u112 112),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2686,Z6806,Z2686,Z2686⟩⟩,⟨⟨Z287,(R Z4060 u90 90),(R Z7512 u28 28),Z287⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨Z1975,(R Z5752 u124 124),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6911,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4622 u112 112),(R Z7688 u28 28),(R (R Z515 u12 12) u43 43)⟩,⟨Z1341,(R (R Z5355 u90 90) u100 100),Z1341,Z1341⟩,⟨(R u107 Z2241 107),Z6079,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3327,Z7051,Z3327,Z3327⟩⟩,⟨⟨Z689,(R Z4978 u93 93),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5470 u56 56) u106 106) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6710,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3528,Z7196,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7413 u28 28),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R (R Z5114 u84 84) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1839 u44 44),(R Z5637 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2772,Z6833,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4162 u84 84) u112 112),Z7547,(R u71 Z318 71)⟩,⟨Z1119,(R Z5269 u106 106),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R (R (R Z5787 u56 56) u106 106) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6937,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4724 u56 56) u120 120) u124 124),(R Z7735 u28 28),(R u76 Z578 76)⟩,⟨Z1384,(R (R Z5376 u90 90) u106 106),Z1384,Z1384⟩,⟨Z2339,Z6325,Z2339,Z2339⟩,⟨Z3378,Z7076,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z5005 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1654,Z1654⟩,⟨Z2579,Z6735,Z2579,Z2579⟩,⟨Z3579,Z7243,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,Z7453,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R (R Z5666 u100 100) u106 106),Z1924,Z1924⟩,⟨(R (R Z2849 u53 53) u56 56),Z6858,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4285 u90 90) u112 112),(R Z7590 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5313 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5846 u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3206 126),Z6980,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4929,(R Z7758 u28 28),Z599⟩,⟨(R Z1472 u30 30),(R Z5407 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),Z6469,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3430,Z7121,Z3430,Z3430⟩⟩,⟨⟨Z754,(R Z5036 u112 112),Z754,Z754⟩,⟨(R u65 Z1698 65),(R (R Z5535 u93 93) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6756,Z2619,Z2619⟩,⟨Z3620,Z7276,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3880,Z7477,(R u76 Z178 76)⟩,⟨Z1024,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1024,Z1024⟩,⟨Z1954,(R (R Z5715 u106 106) u124 124),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4397 u93 93),Z7621,(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5333 u90 90) u93 93) u112 112),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2157 u44 44),(R Z5989 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3256,Z7014,Z3256,Z3256⟩⟩,⟨⟨(R Z651 u93 93),Z4953,Z7802,(R Z651 u93 93)⟩,⟨Z1578,(R Z5433 u106 106),Z1578,Z1578⟩,⟨(R u107 Z2440 107),(R Z6558 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3475,Z7152,Z3475,Z3475⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z5061 u84 84) u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1744,(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),Z1744,Z1744⟩,⟨Z2656,Z6782,Z2656,Z2656⟩,⟨Z3672,Z7314,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40496 ok40496)
