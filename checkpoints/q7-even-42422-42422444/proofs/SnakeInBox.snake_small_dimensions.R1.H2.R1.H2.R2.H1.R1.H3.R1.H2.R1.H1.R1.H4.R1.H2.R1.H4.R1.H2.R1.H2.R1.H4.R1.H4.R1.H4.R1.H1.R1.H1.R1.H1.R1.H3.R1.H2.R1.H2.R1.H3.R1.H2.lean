import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 16107044916) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 6272613642368306118676) (lf 125908377182403) (lf 125908377182403)) (lf 123710025179297)) (node (node (lf 81000834017446539126980612) (lf 126452897726475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 6862963500321660567580) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 828753601639006240) (lf 121509793849541) (lf 121509793849541)) (lf 1621353597059760168)) (node (node (lf 10403111059) (lf 864785695515344940) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 864785693569187884) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 936856486981271620) (lf 6107619411) (lf 6107619411)) (lf 679987)) (node (node (lf 88521223397517) (lf 1080980466318344203) (lf 88521223397517) (lf 88521223397517)) (node (lf 532533) (lf 8486529206778466173004) (lf 532533) (lf 532533)) (lf 1558297154224275530) (lf 3211553))) (node (node (node (lf 1138823) (lf 3277151) (lf 1138823) (lf 1138823)) (node (lf 125355869642914) (lf 123157785346106) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503777987) (lf 8560054943508725055508) (lf 15503777987) (lf 15503777987)) (lf 15369789635)) (node (node (lf 647185) (lf 13690830859) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 837764092583575592) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 7010555471708161441828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1630361895557480490)) (node (node (lf 116558702747794) (lf 105562176487476) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550856883) (lf 981884780365135924) (lf 12550856883) (lf 12550856883)) (lf 117112149942421) (lf 1933532)) (node (node (lf 4228128799) (lf 10469408796) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 8191020978444014092300) (lf 106115691405471) (lf 106115691405471)) (lf 990912328639266970) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 13691076684) (lf 127005875298467) (lf 127005875298467)) (node (lf 127557309087940) (lf 6493992586751244533782) (lf 127557309087940) (lf 127557309087940)) (lf 1044961022799544484)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 105560230330408) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 8560081975002093977638) (lf 13893198023) (lf 13893198023)) (lf 13503521126143398363182)) (node (node (lf 963870386419851398) (lf 7113965579) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 105560230330420) (lf 105015777091751) (lf 105015777091751)) (lf 52232641372183) (lf 3178761)) (node (node (lf 14966579351) (lf 12885426216) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 6493992581253686394892) (lf 106115691389105) (lf 106115691389105)) (lf 53332690001951) (lf 3162431))) (node (node (node (lf 17716871172) (lf 3408241) (lf 17716871172) (lf 17716871172)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 6493992588950267789338) (lf 981897982156300426) (lf 981897982156300426)) (lf 128108608413863)) (node (node (lf 5436219409) (lf 9328558120) (lf 5436219409) (lf 5436219409)) (node (lf 26941189365801) (lf 1035922479140732972) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206735) (lf 7969930279830390702118) (lf 15101206735) (lf 15101206735)) (lf 132507192107241)) (node (node (lf 120409073868947) (lf 1080966172666970123) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115755) (lf 8043645209526441345082) (lf 34638576115755) (lf 34638576115755)) (lf 1549291054346977364) (lf 3326223)) (node (node (lf 123708011454621) (lf 119858310889516) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 7674755338759085572108) (lf 15235326147) (lf 15235326147)) (lf 14967038159) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 117659958689846) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 6125057704176870785044) (lf 14295801989) (lf 14295801989)) (lf 1013431976714764496)) (node (node (lf 112711552868493) (lf 1105960) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 837755296490618908) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 7969885240535582031904) (lf 130305886871693) (lf 130305886871693)) (lf 16175145191)) (node (node (lf 14161240211) (lf 981879282806915083) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8265060173910305767468) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 999913478834339920) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 88521223348365) (lf 119853881704459) (lf 88521223348365) (lf 88521223348365)) (node (lf 434205) (lf 5903624713299868942348) (lf 434205) (lf 434205)) (lf 12765570287405265141786) (lf 3227941))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 131953878499386) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486466157489704943750) (lf 7453367392674450538516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1876069)) (node (node (lf 647199) (lf 14228217940) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 94565113888808) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 8560081973902582349860) (lf 6376005711) (lf 6376005711)) (lf 15906676941)) (node (node (lf 1237015) (lf 112159514787892) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 981886979388424244) (lf 12550824083) (lf 12550824083)) (lf 990910679573217476) (lf 1818814)) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 6051225687487578062860) (lf 12953575583) (lf 12953575583)) (lf 14832853197) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 125358553464916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 7969741119849947774998) (lf 1663051) (lf 1663051)) (lf 61029942616135)) (node (node (lf 1695919) (lf 16107044875) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 119853881704488) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 909828290939273254) (lf 16040714439) (lf 16040714439)) (lf 16175194287)) (node (node (lf 50031738740763) (lf 837769595309211702) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 1008922871206674484) (lf 105015642841239) (lf 105015642841239)) (lf 122610110881943) (lf 3293449)) (node (node (lf 35736342749213) (lf 14630469672) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624272048) (lf 7674593209172499939340) (lf 106115624272048) (lf 106115624272048)) (lf 12913153249393756454942) (lf 3350935))) (node (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 131956428636256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 7674593216869081333786) (lf 44535388921925) (lf 44535388921925)) (lf 131407143297191)) (node (node (lf 11879587985) (lf 112155286634507) (lf 11879587985) (lf 11879587985)) (node (lf 26941055115281) (lf 7084369473998944649260) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027432081) (lf 7674638261661448142890) (lf 14027432081) (lf 14027432081)) (lf 132507192074417)) (node (node (lf 8043618172539877081226) (lf 981890281211904064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 8043744288718243676218) (lf 105015911276699) (lf 105015911276699)) (lf 123709622509781) (lf 3162391)) (node (node (lf 1008911880453079196) (lf 131952938975276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161633475) (lf 5903633724897170210836) (lf 14161633475) (lf 14161633475)) (lf 53332690018385) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 7674584206371291693076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1013430876934635680)) (node (node (lf 6346382602072256233604) (lf 1138740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702989) (lf 1035913683047710748) (lf 3288702989) (lf 3288702989)) (node (lf 130306155323533) (lf 7010510435711887654948) (lf 130306155323533) (lf 130306155323533)) (lf 16175145189)) (node (node (lf 46732801187861) (lf 1035922479140667403) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 8043744281021662281772) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14698569875) (lf 7986667575)) (node (node (lf 720662262378037388) (lf 123152416636939) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244527) (lf 6493920523659648335884) (lf 35738356244527) (lf 35738356244527)) (lf 121510733373595) (lf 3260711))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 126456722931776) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335815) (lf 8560199058696801173524) (lf 14564335815) (lf 14564335815)) (lf 1603336999258325028)) (node (node (lf 1187975) (lf 14630469643) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 119852807651368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 828755801064947750) (lf 7449731147) (lf 7449731147)) (lf 1957999)) (node (node (lf 1252047979033059346) (lf 119856096297012) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1499191) (lf 1080966172666970164) (lf 1499191) (lf 1499191)) (lf 990910679573102740) (lf 3187075)) (node (node (lf 10805829787) (lf 125354795368476) (lf 10805829787) (lf 10805829787)) (node (lf 12819325103) (lf 7453178237092054122508) (lf 12819325103) (lf 12819325103)) (lf 15101304989) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3506539) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 119861129461846) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 7969786155846221561878) (lf 58829979639883) (lf 58829979639883)) (lf 61029808136231)) (node (node (lf 2214731789) (lf 837755301926486044) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 837764092583641132) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 1044936279760633894) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 85232590957988797898440714) (lf 864793387331960843) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 855785096552530070) (lf 1035947767908483124) (lf 855785096552530070) (lf 855785096552530070)) (lf 118211661586583) (lf 3244301)) (node (node (lf 10625756950164884652048) (lf 868392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 7453277316283856453644) (lf 1597507) (lf 1597507)) (lf 15101321435) (lf 3342661))) (node (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 15435907174) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 7453250302382673575962) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 126452897726504) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 8486340038001930223660) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079633) (lf 7969903260431649685546) (lf 16175079633) (lf 16175079633)) (lf 132506789224625)) (node (node (lf 2214830107) (lf 1035933474257109003) (lf 2214830107) (lf 2214830107)) (node (lf 104466155454618) (lf 7896161332227578953792) (lf 104466155454618) (lf 104466155454618)) (lf 15101272279) (lf 3293463)) (node (node (lf 1335331) (lf 13690830900) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 6272586620770541846548) (lf 55531042086981) (lf 55531042086981)) (lf 1585320401457315920) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 112162668904506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229559387742274) (lf 828753600833699860) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 7181492323)) (node (node (lf 7527046286980775231620) (lf 12482723851) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 7896161312436369653788) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 6494019616045590200356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 58830516477995)) (node (node (lf 117108525670547) (lf 100064886702132) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (lf 1531272257522516036) (lf 1769656)) (node (node (lf 990879889489035404) (lf 1080990361923141643) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732417495893667069982) (lf 7305577262904345001996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 120410684874907) (lf 3162411))) (node (node (node (lf 106501) (lf 3506533) (lf 106501) (lf 106501)) (node (lf 10847144907794660253730) (lf 117661435084876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638077637) (lf 7305631311597431685142) (lf 15638077637) (lf 15638077637)) (lf 128108474179749)) (node (node (lf 1302667) (lf 15033524320) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 954865381221548072) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 7010555472807673069606) (lf 14027448523) (lf 14027448523)) (lf 61030076833839)) (node (node (lf 118209782145171) (lf 125351036878859) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 981890277923356724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 52232775720983) (lf 3260675)) (node (node (lf 10671579287) (lf 11543085096) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 6125039685380314759180) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8265136760400524181660) (lf 3359031))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 131955757547606) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 6125039693076896153626) (lf 120410416455883) (lf 120410416455883)) (lf 128108608643271)) (node (node (lf 401425) (lf 85769020735499) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 963864884029063212) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 7674737338654227218470) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129454063665)) (node (node (lf 120407060603027) (lf 1026922976333217803) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (lf 999917878962077846) (lf 3211535)) (node (node (lf 123705863954589) (lf 102266124582956) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 882806691430170636) (lf 6644359235) (lf 6644359235)) (lf 122610245099727) (lf 3260743))) (node (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 837755296490520604) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 936849887898239002) (lf 114912724082885) (lf 114912724082885)) (lf 57731273498665)) (node (node (lf 10134659219) (lf 94561490010123) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 7896071249239915102252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906966672) (lf 8560145030894435418160) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085498367650955440)) (node (node (lf 2214830101) (lf 1035940071326973963) (lf 2214830101) (lf 2214830101)) (node (lf 532539) (lf 8412697187890150195264) (lf 532539) (lf 532539)) (lf 1777877) (lf 3244315)) (node (node (lf 11208532131) (lf 15033172020) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 7674539170375017906196) (lf 13758931139) (lf 13758931139)) (lf 123710025212121) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 105565330604086) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 7010483405318030360596) (lf 14295867589) (lf 14295867589)) (lf 123710025113761)) (node (node (lf 86321394720901) (lf 10470088732) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288703019) (lf 7084324429206577840156) (lf 3288703019) (lf 3288703019)) (node (lf 130305886871749) (lf 7674593220167616217120) (lf 130305886871749) (lf 130305886871749)) (lf 132506789404901)) (node (node (lf 12013723795) (lf 864785690750451723) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 8855301941074556616748) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 936857586492899398) (lf 14430150867) (lf 14430150867)) (lf 1666396739890462770)) (node (node (lf 121506840682651) (lf 1035945568885194763) (lf 121506840682651) (lf 121506840682651)) (node (lf 532525) (lf 1035940071595622476) (lf 532525) (lf 532525)) (lf 1558297154224275482) (lf 3244321))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 125356808634426) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430101703) (lf 7674638249566820237332) (lf 14430101703) (lf 14430101703)) (lf 15369789603)) (node (node (lf 253963) (lf 13691347020) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 918828887084204072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7305703376888051138596) (lf 1695823) (lf 1695823)) (lf 16175177957)) (node (node (lf 116558232961156) (lf 105557411659787) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388643) (lf 864793387331960884) (lf 12282388643) (lf 12282388643)) (lf 121510599237829) (lf 16040845503)) (node (node (lf 6375612447) (lf 100066027552796) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 8559955859918876213260) (lf 12953575611) (lf 12953575611)) (lf 999919527894007962) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 131955086458956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127557845958852) (lf 6494001593950499291158) (lf 127557845958852) (lf 127557845958852)) (lf 1062975421309026468)) (node (node (lf 1695879) (lf 1106026) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 954875276826345512) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 855785095410728998) (lf 14966972619) (lf 14966972619)) (lf 13503516619794991923246)) (node (node (lf 7896026205551422750854) (lf 9329000500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 1080969471201902644) (lf 105015777091735) (lf 105015777091735)) (lf 119311441748167) (lf 3211529)) (node (node (lf 14966841503) (lf 13690830888) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 7453223273088327909388) (lf 106115691389089) (lf 106115691389089)) (lf 52232909938767) (lf 3244351))) (node (node (node (lf 145138219352068) (lf 3441009) (lf 145138219352068) (lf 145138219352068)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 7453223280784909303834) (lf 981896882577490058) (lf 981896882577490058)) (lf 131407143526599)) (node (node (lf 10805715085) (lf 100059182333963) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688745) (lf 94565113954348) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948559) (lf 8560226090190170095654) (lf 16174948559) (lf 16174948559)) (lf 132507192107217)) (node (node (lf 6862900449933387776138) (lf 918839882200645643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 8412580091001303466042) (lf 34638576050203) (lf 34638576050203)) (lf 189121973370964) (lf 3178773)) (node (node (lf 123708011454609) (lf 123156845821996) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 7969930265536739541004) (lf 13624729795) (lf 13624729795)) (lf 14967038111) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 119858981978166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 6493992585651732906004) (lf 15369543813) (lf 15369543813)) (lf 1013431976714764448)) (node (node (lf 95118293049477) (lf 1138728) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251149) (lf 864776894657495068) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323589) (lf 6272640672762163413028) (lf 130306155323589) (lf 130306155323589)) (lf 16175145191)) (node (node (lf 7748434236364146507923) (lf 1008900880973791243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 7896161321232462676012) (lf 132504104607889) (lf 132504104607889)) (lf 14698602707) (lf 15168323762)) (node (node (lf 121506840682645) (lf 1080983764853276683) (lf 121506840682645) (lf 121506840682645)) (node (lf 368669) (lf 6051198665889813790732) (lf 368669) (lf 368669)) (lf 122610379350227) (lf 3162407))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (node (lf 14027382981) (lf 7674728321559367811092) (lf 14027382981) (lf 14027382981)) (lf 57731139018789)) (node (node (lf 647215) (lf 14362402902) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 102258474123304) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 936849888569327652) (lf 7449747535) (lf 7449747535)) (lf 15906676909)) (node (node (lf 47830836371475) (lf 116553870114827) (lf 47830836371475) (lf 47830836371475)) (node (lf 837769598262853778) (lf 1008908577555300404) (lf 837769598262853778) (lf 837769598262853778)) (lf 990910679573217428) (lf 15973728446)) (node (node (lf 4228112407) (lf 117658213859356) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 6125012663782550487052) (lf 105015911309487) (lf 105015911309487)) (lf 14832853149) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 8560036930209727168534) (lf 50033081294923) (lf 50033081294923)) (lf 61029942616103)) (node (node (lf 7600842271574581133446) (lf 774704900767711243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1035951066443415592) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 936849888703545382) (lf 16040845519) (lf 16040845519)) (lf 16040911055)) (node (node (lf 85231410240267290920763402) (lf 837769595577647158) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 1080980466318344244) (lf 100617327796375) (lf 100617327796375)) (lf 119311441649815) (lf 3326217)) (node (node (lf 53328528777233) (lf 15033172008) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115624272032) (lf 7969741114352389636108) (lf 106115624272032) (lf 106115624272032)) (lf 12913153249393488019486) (lf 3547567))) (node (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 126459138850916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 7969741122048971030554) (lf 44535388921869) (lf 44535388921869)) (lf 1071984270166999238)) (node (node (lf 14027071633) (lf 119852807553035) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 7084387488397454164012) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 936849888971980842) (lf 132506252353741) (lf 132506252353741)) (lf 132507191877809)) (node (node (lf 1286173) (lf 1008911878707740736) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 981886980462428218) (lf 105015911211163) (lf 105015911211163)) (lf 14564384981) (lf 3211543)) (node (node (lf 8265006124671624773776) (lf 12214255668) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 6051207677487115059220) (lf 15235375299) (lf 15235375299)) (lf 53332690018337) (lf 3457357)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 12214681654) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 7969732111551181389844) (lf 1630279) (lf 1630279)) (lf 1859683)) (node (node (lf 7526974222789667537028) (lf 12214919222) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020201997) (lf 1080949679992504348) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 7305658340891777351716) (lf 121509793800333) (lf 121509793800333)) (lf 1908965)) (node (node (lf 46732801122309) (lf 94565113888779) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 8265123224305089069100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8043744303020015894674) (lf 15638143161)) (node (node (lf 990879889489084564) (lf 1035953265466703883) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356211759) (lf 828743704692031500) (lf 35738356211759) (lf 35738356211759)) (lf 122610245066955) (lf 3309863))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 12885770304) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077639) (lf 7969930269934786052116) (lf 15638077639) (lf 15638077639)) (lf 1603338648727093284)) (node (node (lf 1302673) (lf 14630871130) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 7113965608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 7453250308979743342630) (lf 6375989319) (lf 6375989319)) (lf 62129856929895)) (node (node (lf 1252047979033116695) (lf 123154362794036) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638307581975) (lf 918839882200645684) (lf 34638307581975) (lf 34638307581975)) (lf 1761367) (lf 3195139)) (node (node (lf 10805829783) (lf 126454307012636) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 8191048000041778364428) (lf 12819325087) (lf 12819325087)) (lf 14832804045) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3539307) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 123159664394326) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 7969885235038023893014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 108203214782563847118798886)) (node (node (lf 3288473613) (lf 864776894657298443) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 1071957877524906022) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 85232590957989897410068490) (lf 864793392365174842) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 828762948696850582) (lf 119853881704500) (lf 828762948696850582) (lf 828762948696850582)) (lf 122609976533143) (lf 3260685)) (node (node (lf 87046201075363972919820304) (lf 16107044904) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 7674638245168773726220) (lf 4765294659) (lf 4765294659)) (lf 15101321431) (lf 3162439))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 131956831289446) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 7674611231267590848538) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1071983720075411622)) (node (node (lf 1543675923) (lf 126453166161960) (lf 1543675923) (lf 1543675923)) (node (lf 62125695639569) (lf 8855274919476792344620) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101206673) (lf 8191264189316566958122) (lf 15101206673) (lf 15101206673)) (lf 1085498367919587536)) (node (node (lf 15944730714125) (lf 105560230330379) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 8043735284817523802176) (lf 104466155389082) (lf 104466155389082)) (lf 1777879) (lf 3326231)) (node (node (lf 2617548835) (lf 14227767348) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 7010456383720266088468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1585320401457315872) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229559387799623) (lf 7969741118750436147220) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 6913024067)) (node (node (lf 139275) (lf 12483387450) (lf 139275) (lf 139275)) (node (lf 130304007577771) (lf 8043735265026314502172) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 7010528450110397169700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1630363545429098570)) (node (node (lf 117108525670533) (lf 102263641554996) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 1008900881645305900) (lf 3691421747) (lf 3691421747)) (lf 1531272257522515988) (lf 15571026104)) (node (node (lf 1302559) (lf 131948912394251) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 7453151215494289850380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 999920078253867210) (lf 3195179))) (node (node (node (lf 172037) (lf 3539301) (lf 172037) (lf 172037)) (node (lf 10847144912193109426215) (lf 123158993305676) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15638143173) (lf 7969714098252183502870) (lf 15638143173) (lf 15638143173)) (lf 130307497435301)) (node (node (lf 1433739) (lf 15301927012) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 918839882200645672) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 7305703377987562766374) (lf 14027448519) (lf 14027448519)) (lf 13503521126143666995246)) (node (node (lf 819742003734659206) (lf 125353654517812) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 1008911876090232884) (lf 105015777091763) (lf 105015777091763)) (lf 48934106488855) (lf 3318163)) (node (node (lf 12819095707) (lf 426024) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 6272613637970259607564) (lf 1581121) (lf 1581121)) (lf 1826911) (lf 3408183))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 125358956118106) (lf 7046766629) (lf 7046766629)) (node (lf 120410416439491) (lf 6272613645666841002010) (lf 120410416439491) (lf 120410416439491)) (lf 128108608643239)) (node (node (lf 663569) (lf 1080949679992307723) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 981879282806980652) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078755344) (lf 7969885243834116915238) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1657386792662138960)) (node (node (lf 120409073885339) (lf 1035930175722176523) (lf 120409073885339) (lf 120409073885339)) (node (lf 12886417590) (lf 8486511180285328752694) (lf 12886417590) (lf 12886417590)) (lf 999917328870719638) (lf 3244303)) (node (node (lf 123708011454623) (lf 105564659515436) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 909828289194442764) (lf 13356277955) (lf 13356277955)) (lf 14967070935) (lf 3293511))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 864776894657396764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301387) (lf 7674755346455666966554) (lf 121510062301387) (lf 121510062301387)) (lf 62129454243881)) (node (node (lf 10403094675) (lf 94567328546860) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 8043645201829859950636) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728595) (lf 7969903263730184568880) (lf 1728595) (lf 1728595)) (lf 1085497268139327664)) (node (node (lf 2214830093) (lf 112157300195339) (lf 2214830093) (lf 2214830093)) (node (lf 483381) (lf 8486484164185122619456) (lf 483381) (lf 483381)) (lf 1843417) (lf 3277083)) (node (node (lf 11476967587) (lf 15301640244) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 8559982885914686996500) (lf 14295802051) (lf 14295802051)) (lf 123710025212113) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 112162400469046) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 7305631310497920057364) (lf 15369609413) (lf 15369609413)) (lf 123709890896033)) (node (node (lf 95118293082253) (lf 10469212171) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8486276978811053899804) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7453250305681208459296) (lf 112713566560397) (lf 112713566560397)) (lf 15638257893)) (node (node (lf 14161207443) (lf 918828887084204043) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 7822338316140471222316) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1071965575314260038) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 86322065875085) (lf 1026940568519524363) (lf 86322065875085) (lf 86322065875085)) (node (lf 532509) (lf 5534689831825006821388) (lf 532509) (lf 532509)) (lf 1558297154224209946) (lf 3277089))) (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 126456320278586) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503843527) (lf 8560081965106489327636) (lf 15503843527) (lf 15503843527)) (lf 15504007331)) (node (node (lf 385035) (lf 14228185172) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 954857684640038952) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 7453277329477995986980) (lf 5436465227) (lf 5436465227)) (lf 16175177933)) (node (node (lf 954848892909928580) (lf 105562444922932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 918836583665713204) (lf 12282388627) (lf 12282388627)) (lf 119311307415701) (lf 1949918)) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 8781316788803793485836) (lf 12953575607) (lf 12953575607)) (lf 15101305051) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557846040774) (lf 828753600967917590) (lf 127557846040774) (lf 127557846040774)) (lf 1062977070777794724)) (node (node (lf 1433759) (lf 868363) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 963886874261880872) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 882806693175001126) (lf 16040714443) (lf 16040714443)) (lf 16175194343)) (node (node (lf 1269787) (lf 131948911951883) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 1008918473160097844) (lf 101717107859607) (lf 101717107859607)) (lf 119311441748119) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 14227767336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 6494001588452941152268) (lf 106115691323553) (lf 106115691323553)) (lf 12913153249393756520526) (lf 3277119))) (node (node (node (lf 17717067780) (lf 3457393) (lf 17717067780) (lf 17717067780)) (node (lf 32438747488291) (lf 126458870415456) (lf 32438747488291) (lf 32438747488291)) (node (lf 981897982089117834) (lf 828753601236353050) (lf 981897982089117834) (lf 981897982089117834)) (lf 131407143526567)) (node (node (lf 11879456909) (lf 102263909990440) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1080958476085526572) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206733) (lf 8560262118987189125158) (lf 15101206733) (lf 15101206733)) (lf 132507192107185)) (node (node (lf 8043492070650799079562) (lf 954868679756480523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11584834533905444192282) (lf 864793390150582330) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 189122443157590) (lf 3195157)) (node (node (lf 864779649745649808) (lf 125355869110316) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161600707) (lf 8781623033578455236620) (lf 14161600707) (lf 14161600707)) (lf 8265145767599913156766) (lf 3260747)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7305649324896429572116) (lf 117111747289221) (lf 117111747289221)) (lf 1013431976714698912)) (node (node (lf 112710479093893) (lf 11543830572) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703013) (lf 981870486713958428) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 6494001601647080685604) (lf 114912724033677) (lf 114912724033677)) (lf 1908967)) (node (node (lf 1220629) (lf 1026915279751708683) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 8043735273822407524396) (lf 864788446912544912) (lf 864788446912544912)) (lf 14430134419) (lf 7986798679)) (node (node (lf 121506840682637) (lf 1026943867054456843) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 6124985642184786214924) (lf 1564735) (lf 1564735)) (lf 122610379350219) (lf 3211559))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 123158187999296) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564253893) (lf 7969885233938512265236) (lf 14564253893) (lf 14564253893)) (lf 1603338648727339076)) (node (node (lf 9961593105864873607178) (lf 14362001419) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1062946280693907620) (lf 105557411659816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 1044936279626416164) (lf 5302214727) (lf 5302214727)) (lf 15906480301)) (node (node (lf 1252030385236402194) (lf 117653515960331) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3557072917) (lf 1026922976333217844) (lf 3557072917) (lf 3557072917)) (lf 972894631594852500) (lf 15973728446)) (node (node (lf 6375596055) (lf 119857237147676) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 6272586616372495335436) (lf 105015911309471) (lf 105015911309471)) (lf 15101305045) (lf 3260721))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 14227947604) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 6494019608349008805910) (lf 58829174317131) (lf 58829174317131)) (lf 57731273252903)) (node (node (lf 1187857) (lf 85765396856843) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 125351439925288) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 972878685722574886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911023)) (node (node (lf 85232590831888008332066826) (lf 864791193073483830) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 1008926169741606964) (lf 105015642742935) (lf 105015642742935)) (lf 122609976631495) (lf 3178765)) (node (node (lf 53330676293661) (lf 15301640232) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624206496) (lf 8560036924712169029644) (lf 106115624206496) (lf 106115624206496)) (lf 12913148743045081579550) (lf 3195205))) (node (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 15301689444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 8560036932408750424090) (lf 42336231399437) (lf 42336231399437)) (lf 1071984270166999206)) (node (node (lf 14027202705) (lf 123151745089547) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 7822257251347178405932) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 7453340383171314171946) (lf 123709085556881) (lf 123709085556881)) (lf 132507057856689)) (node (node (lf 18143888236565) (lf 1008911876090232843) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 7822338327135587500096) (lf 102816351084699) (lf 102816351084699)) (lf 14564384981) (lf 3227927)) (node (node (lf 1008911880453079184) (lf 12482723892) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 6051225691885624573972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332689952801) (lf 3490125)))) (node (node (node (node (lf 9518817198302440800260) (lf 3473755) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528894308389) (lf 131953610063926) (lf 55528894308389) (lf 55528894308389)) (node (lf 1468220762757849154) (lf 8560027921910960783380) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 6913040483)) (node (node (lf 7527046280383705464964) (lf 12214255627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 7084387479601361141788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886822541) (lf 7969741127546529169444) (lf 130305886822541) (lf 130305886822541)) (lf 1974505)) (node (node (lf 10182836931262867980292) (lf 1080958476085461003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080969475564880016) (lf 8412697176895033917484) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1744981) (lf 1900760)) (node (node (lf 990879889489084556) (lf 1080989262411497483) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576148527) (lf 7010429357724455305228) (lf 34638576148527) (lf 34638576148527)) (lf 122610245066907) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143175) (lf 8560262109091584475156) (lf 15638143175) (lf 15638143175)) (lf 128108474425509)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 7674611237864660615206) (lf 7449731143) (lf 7449731143)) (lf 62129856897103)) (node (node (lf 10256777044239291965458) (lf 123151745187851) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11437512784544503578662) (lf 954868679756480564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 48934106587207) (lf 3227907)) (node (node (lf 12819112095) (lf 10469851164) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 8781343810401557757964) (lf 12819292335) (lf 12819292335)) (lf 14832803997) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 7046766631) (lf 125358687682646) (lf 7046766631) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 7969930271034297679894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 108203214755541699262988326)) (node (node (lf 5435957261) (lf 1026906486276390940) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 918828887084269612) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 8560145025396877279270) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856913457)) (node (node (lf 102815008792731) (lf 1008908580172857402) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 1026943867054456884) (lf 855785096552431766) (lf 855785096552431766)) (lf 999917878962176198) (lf 3326221)) (node (node (lf 10625756967207516225552) (lf 11543150636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 7969786150348663422988) (lf 5033730115) (lf 5033730115)) (lf 15101321423) (lf 3211591))) (node (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 16107044970) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 7453277323980437848090) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1908841)) (node (node (lf 1812111379) (lf 9329000488) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 7527136367765052981292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16174948497) (lf 936849889374634032) (lf 16174948497) (lf 16174948497)) (lf 1085498367919587504)) (node (node (lf 1946378261) (lf 1080969471201902603) (lf 1946378261) (lf 1946378261)) (node (lf 102816283967642) (lf 8043744292016778559552) (lf 102816283967642) (lf 102816283967642)) (lf 15101272277) (lf 3162395)) (node (node (lf 2885984291) (lf 14362001460) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 7305604288900155785236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1585320401457250336) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 117660227125306) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511682) (lf 8560036929110215540756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 6913024035)) (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8043744272225569259548) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 7453250307880231714852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1630363545429098538)) (node (node (lf 85771907383428) (lf 102258474123275) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959857203) (lf 837769590141796404) (lf 3959857203) (lf 3959857203)) (lf 1531270608053633044) (lf 15571026104)) (node (node (lf 2214846491) (lf 10469310492) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 7674512144379207122956) (lf 106115691405495) (lf 106115691405495)) (lf 999920078253867162) (lf 3244331))) (node (node (node (lf 303109) (lf 3359079) (lf 303109) (lf 303109)) (node (lf 10847144912193109418018) (lf 125358016593996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15638143185) (lf 6125057705276382412822) (lf 15638143185) (lf 15638143185)) (lf 1062977070778040516)) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 981890277923356712) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 7674638259462424887334) (lf 14966989007) (lf 14966989007)) (lf 110620845065368920025317422)) (node (node (lf 963857191810515078) (lf 126450682724363) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957927) (lf 1026926274868150324) (lf 101717107957927) (lf 101717107957927)) (lf 52232641470535) (lf 3350935)) (node (node (lf 14966579355) (lf 12214255656) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 7010483400919983849484) (lf 35738356162593) (lf 35738356162593)) (lf 53332690034775) (lf 3473719))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 126458467762266) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 7453205266386399789082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407277777095)) (node (node (lf 3288604689) (lf 94560953106443) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1008900880973856812) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 8560181054193896308774) (lf 14027448525) (lf 14027448525)) (lf 1657386792662138928)) (node (node (lf 102815008776339) (lf 102261695397899) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 7527136375461634375738) (lf 1531963) (lf 1531963)) (lf 1777753) (lf 3260687)) (node (node (lf 106113677893777) (lf 112161729380396) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 936849886958714892) (lf 13624713411) (lf 13624713411)) (lf 14967070927) (lf 3342663))) (node (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 954848888546983964) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 7969930273233320935450) (lf 130306155323595) (lf 130306155323595)) (lf 62129454227497)) (node (node (lf 12013707411) (lf 837764092583575563) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645356941328) (lf 8265006130714777223212) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5839167571) (lf 7969930285327948841008) (lf 5839167571) (lf 5839167571)) (lf 811091)) (node (node (lf 1946329101) (lf 1080976068271767563) (lf 1946329101) (lf 1946329101)) (node (lf 483373) (lf 981890278997311552) (lf 483373) (lf 483373)) (lf 1794139) (lf 3293467)) (node (node (lf 12013838499) (lf 15435874356) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 6051252713483388846100) (lf 15369543875) (lf 15369543875)) (lf 123710025212065) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 116560447045686) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 8560009907512451268628) (lf 13758931077) (lf 13758931077)) (lf 123709622460577)) (node (node (lf 112710479126669) (lf 10470121500) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 8855211860285916020764) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 936849888300892192) (lf 121509793849485) (lf 121509793849485)) (lf 15638257893)) (node (node (lf 12013756563) (lf 954857684640038923) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 8043699245025388494892) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 936859785516154954) (lf 14295916739) (lf 14295916739)) (lf 1859763)) (node (node (lf 121506572230797) (lf 1035947767908483083) (lf 121506572230797) (lf 121506572230797)) (node (lf 434221) (lf 5682263784414951669772) (lf 434221) (lf 434221)) (lf 1558295504352788506) (lf 3195173))) (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 12483117114) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909063) (lf 936849887495585812) (lf 15503909063) (lf 15503909063)) (lf 1035953273856082082)) (node (node (lf 385055) (lf 14227767307) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 981879282806915112) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 7969786163542802956324) (lf 5436465223) (lf 5436465223)) (lf 16175177901)) (node (node (lf 116558702747780) (lf 112155286732811) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824099) (lf 954865381221548084) (lf 12550824099) (lf 12550824099)) (lf 121510330671253) (lf 1949886)) (node (node (lf 4228112411) (lf 112160655638556) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 5682272791614206427148) (lf 12953575599) (lf 12953575599)) (lf 14832853205) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 123159530176596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127557846040772) (lf 7674593214670058078230) (lf 127557846040772) (lf 127557846040772)) (lf 1892455)) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 116555346772008) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 891813892429758502) (lf 14966972615) (lf 14966972615)) (lf 16175194319)) (node (node (lf 50031738724379) (lf 131950724382772) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 963886874261880884) (lf 105015642841255) (lf 105015642841255)) (lf 122610110881991) (lf 3260681)) (node (node (lf 1318945) (lf 14362001448) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 828753600296828940) (lf 106115288670369) (lf 106115288670369)) (lf 105784551419033653416149022) (lf 3309887))) (node (node (node (lf 17717067792) (lf 3482023) (lf 17717067792) (lf 17717067792)) (node (lf 90067113590792198824411146) (lf 15033253984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 7453232287984164061210) (lf 1679437) (lf 1679437)) (lf 127008828350631)) (node (node (lf 14026940557) (lf 105562444922920) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 6863008545114027376684) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174948557) (lf 7453277332776530870314) (lf 16174948557) (lf 16174948557)) (lf 132507192074449)) (node (node (lf 8043618172539944263818) (lf 981890277923356683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 8043735281518988918842) (lf 105015911276715) (lf 105015911276715)) (lf 189122443157588) (lf 3227925)) (node (node (lf 1008894837821505680) (lf 11543593004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235342531) (lf 5682272796012252938260) (lf 15235342531) (lf 15235342531)) (lf 1843297) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (node (lf 125907840311429) (lf 7453223277486374420500) (lf 125907840311429) (lf 125907840311429)) (lf 1013431976446263456)) (node (node (lf 112711552966797) (lf 1105972) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1008892084880834588) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 828753601907441700) (lf 121510062301325) (lf 121510062301325)) (lf 16175145189)) (node (node (lf 46732801122323) (lf 1026915282369413164) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080969475564880044) (lf 8265096202707324796972) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14698569923) (lf 7986798647)) (node (node (lf 121506572181645) (lf 1035951066443415563) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244535) (lf 6272559594774731063308) (lf 35738356244535) (lf 35738356244535)) (lf 122610379350171) (lf 3227943))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 125357211287616) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995717) (lf 7674755343157132083220) (lf 15637995717) (lf 15637995717)) (lf 1603338648727339044)) (node (node (lf 1187979) (lf 14630838362) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 112155286732840) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 6494019617145101828134) (lf 6375989323) (lf 6375989323)) (lf 1080994217999302828)) (node (node (lf 1252047977422446610) (lf 119852807651339) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1387137825643986964) (lf 1035930175722176564) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 990909030104334484) (lf 3162371)) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 7305604284502109274124) (lf 12819325111) (lf 12819325111)) (lf 15101305037) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 131955623329876) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 7453250300183650320406) (lf 58829979623499) (lf 58829979623499)) (lf 56631493189671)) (node (node (lf 139277) (lf 85771235524636) (lf 139277) (lf 139277)) (node (lf 12819243183) (lf 819749693805723692) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 999900283486847014) (lf 1712209) (lf 1712209)) (lf 1080995317645164718)) (node (node (lf 85232590957989897477251082) (lf 864793392096739386) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855785096552530086) (lf 1026940568519524404) (lf 855785096552530086) (lf 855785096552530086)) (lf 122609976631447) (lf 3195149)) (node (node (lf 10625612834976808796176) (lf 15435874344) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115221553312) (lf 7453250294686092181516) (lf 106115221553312) (lf 106115221553312)) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 131956697071716) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 6494019610548032061466) (lf 44535388872717) (lf 44535388872717)) (lf 1044962122311188646)) (node (node (lf 936845490254913676) (lf 125351036780555) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 62125695672337) (lf 8412553061706957799468) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 7674755355251759988778) (lf 132505178579089) (lf 132505178579089)) (lf 132507057660081)) (node (node (lf 18143888236557) (lf 1026926274868150283) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 8043699256020504772672) (lf 104466155454634) (lf 104466155454634)) (lf 15101272279) (lf 3277079)) (node (node (lf 1008911880453062800) (lf 12885426228) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613893) (lf 6125012668180596998164) (lf 1613893) (lf 1613893)) (lf 53332287299617) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229558850871362) (lf 6494001592850987663380) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 7181475939)) (node (node (lf 7527046286980976582794) (lf 12483354682) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 8264979100320919928860) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 8560036937906308562980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 61030076604459)) (node (node (lf 10182981046450943836164) (lf 100064618266676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564863632) (lf 8855419034664868462636) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 48933972254741) (lf 1900728)) (node (node (lf 990878240020267148) (lf 126450951569419) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96111964126363120197550110) (lf 7231790286609372577804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122610245001371) (lf 3522857))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 10846928735012546469922) (lf 116561923440716) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14564335813) (lf 8781695095570539806740) (lf 14564335813) (lf 14564335813)) (lf 130307766132901)) (node (node (lf 1695889) (lf 15033171979) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 864793387331960872) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 828759099599880230) (lf 7449862223) (lf 7449862223)) (lf 62129856897071)) (node (node (lf 100615985488019) (lf 123154631229492) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 963875879145439284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 52232775721031) (lf 3252619)) (node (node (lf 14966595743) (lf 131951865233436) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 6051252709085342334988) (lf 12819292319) (lf 12819292319)) (lf 14832738461) (lf 3522869))) (node (node (node (lf 882795696851353733) (lf 3244399) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288670245) (lf 126458199326806) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385788735498) (lf 6051252716781923729434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407277777123)) (node (node (lf 270353) (lf 1035913683047514123) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 954857684640104492) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 7674728331454972461094) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856716849)) (node (node (lf 102814874558611) (lf 1008908577555300363) (lf 102814874558611) (lf 102814874558611)) (node (lf 855784546461073558) (lf 123152416636980) (lf 855784546461073558) (lf 855784546461073558)) (lf 972895731106496662) (lf 3162383)) (node (node (lf 106113677910173) (lf 100067101294636) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8560081960708442816524) (lf 5033746499) (lf 5033746499)) (lf 15101321375) (lf 3227975))) (node (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 85765396955164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920055308) (lf 7674638252865355120666) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129454243941)) (node (node (lf 1812127763) (lf 94567060111404) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 7822284272944942678060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 1044936280431722544) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896)) (node (node (lf 18143888187405) (lf 1026932871938015243) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 8265123235300205346880) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101272277) (lf 3195163)) (node (node (lf 2886000675) (lf 14630469684) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 7453178241490100633620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1585320401054597152) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 119859250413626) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893165251) (lf 7674611227969055965204) (lf 13893165251) (lf 13893165251)) (lf 15504023779)) (node (node (lf 385041) (lf 13691314252) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 94561490010152) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 828759099465662500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1630363545428901930)) (node (node (lf 954848892909928580) (lf 102263909990452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 864791188308672564) (lf 3959873587) (lf 3959873587)) (lf 1531272257522401300) (lf 1941725)) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 7969660049559096819724) (lf 106115691405487) (lf 106115691405487)) (lf 999920078253801626) (lf 3260715))) (node (node (node (lf 565253) (lf 3408231) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 126457528238156) (lf 127005338427555) (lf 127005338427555)) (node (lf 118761216065732) (lf 6272631657866327261206) (lf 118761216065732) (lf 118761216065732)) (lf 1062977070778040484)) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1035933474257109032) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7969786164642314584102) (lf 16040730831) (lf 16040730831)) (lf 13503521126143666798638)) (node (node (lf 963870385950048390) (lf 126453166161972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1035933474257109044) (lf 101717107957911) (lf 101717107957911)) (lf 65427317907527) (lf 3482023)) (node (node (lf 12819095703) (lf 12482723880) (lf 12819095703) (lf 12819095703)) (node (lf 4362477601) (lf 6272631652368769122316) (lf 4362477601) (lf 4362477601)) (lf 53332690034719) (lf 3522875))) (node (node (node (lf 145138219352068) (lf 3375473) (lf 145138219352068) (lf 145138219352068)) (node (lf 10920940892388331929636) (lf 14630600794) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 927853687049044106) (lf 6272631660065350516762) (lf 927853687049044106) (lf 927853687049044106)) (lf 131407277777063)) (node (node (lf 5436088337) (lf 3489988619) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1026915279751774252) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7969903258232626429990) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792259289136)) (node (node (lf 120409073901723) (lf 102263910383674) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959775259) (lf 7822284280641524072506) (lf 3959775259) (lf 3959775259)) (lf 53332287348821) (lf 3293455)) (node (node (lf 123705863938193) (lf 116559775957036) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 7969885229540465754124) (lf 14161584323) (lf 14161584323)) (lf 14967070879) (lf 3162443))) (node (node (node (lf 81000833945388945089052676) (lf 9060024331) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 774704901304713244) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 6494001599448057430048) (lf 114912724082829) (lf 114912724082829)) (lf 13282160193960349040680)) (node (node (lf 14161191059) (lf 837764098019508268) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 8486367059599694495788) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 909834889216999492) (lf 6107603027) (lf 6107603027)) (lf 811059)) (node (node (lf 88521223397525) (lf 1035944469373550603) (lf 88521223397525) (lf 88521223397525)) (node (lf 483357) (lf 8855419045659984740416) (lf 483357) (lf 483357)) (lf 52232909840411) (lf 3178785)) (node (node (lf 15235063971) (lf 868404) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 6125039689778361270292) (lf 117111747289283) (lf 117111747289283)) (lf 123710025179345) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p35854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c147804300f93a8634583149d3f01d40de8e969d3b05e40e84e9b80b606cc1a2813a9a3f06cc065475d80ee347a056c75d01593a6607684bb01953a5e0768e59897a032a39ec73d01011db627886108eb702b43ad88730eda39640964e958dae135a749c3bd039d3a460378dfe9d1f1f4c3a04e8d80e21cec7314e8b8eee1f52744c86d107d3a1e1eb8e5a9bb337640564e85857e3692741c0ed1cfd3a063ea87e190f21f8273fc0770596032a230c07908c11d5e056875710ee1d0403180051c7139f618480ca9bb702b46ed812e8faf02b43ab875b10ee21cc3a087d71cf7018473cc0070829119603c84649cef016c16680ca9ceb019c739ce0103a939b60d3806d1cd939c62f384d49cdf0ccc6db4e6d81ee39ae1998dfe9cd313a40654e678c52088a732c0390101395606c84ad1ca9398e2528e6187ae105a72fc0d90966193472a4e5d815a1d5c43b87ef09ad1d863b080ac9cb71a5c22b4e598662090a697c5ed1a5d395e3a287f29cab097439b4e538eae02b2728c683044138e66d3823890f738e4056486d90f621b43814e4f8de20c52726c7ef09a9392e06b80669c93093c01e805e9c8f1d143d54e459b3e019a721c0d704a20ae46db4e41807e018271fc3bd05f538f62f684d89c77066c05980c50d820e6436883bb062936de6f288230f2608dc00780051b6d37963a487711bc937666ec823a9c731d743e2c8590f8938de37883109b7702b46dd81d49c6b09fc1864e3381ee069403783630666052c70e8e319bba1de26e0c015015a370439947a190461e826e3c0771b8d38be02c81c10a9204f23e7c8730f9d38b60fd82ae9c571ba469947dd8f921f72714c8230ef91cf639e80ac9c4f07ec10f47598eb202b26e1c363015a370c0a54d2f815a136469787569c4b00ec06b816d00c21d9408a4e239c02073a6e7c1f91b9d3886067807d00c2387e3a287509c3b03dc096426786c6099a70dc5010b7a160a432c05b10c9386627f85189c2f01bc1334b6586f60e045b24e15860e087a709c7f90f921d526fbc07301ca0a8c6fb4e1193fe383e526811113693836166824290cb0b34432481190f62042705cddd0f391d7e3af80ac8ffb21ec3fe4e0983c20f326cec0e31b391d963b288790e85381e25f80ca95030dec5404da980b206fc6d4479990ee1e62702c1f70ca208f2701c8730f1d38063c1874590e61d126ffc0ad1bb604d26fec0eb0c0e07b26fdc79b0f520bda3a7c8790e9d36866d082f69bf318bc6d6c7031b5a20c26fbc04d012137d603781f71bd209a43c68df190f21e6a6eccdd90f1d1e2e0ce816f015a01fc39ec75710ee1d3239dc7dd015a1cf43b047318f161e4c398873b0e821f6c6f84df38eb602b239bc0ad0eae1d6c39887370e821f5c6f8cdd500c537be05684170eb637b643987d69bd71e4c41187da9bd307dc11c4de787ae150420e4de580be000c09642f985f202b23d4c8790f51378e03c8de18972032a6efcddb0159375e6eb80ac9bbb21cc3b64ddb8eda3766439875a9baf1d746a3812c85f31d7c17c87af8e761eba6eac007082d367603981891b391da643b87689ba700f406b8dd180be367e0568d9f0e81373e16c805b0682090a3bdc8590ef52b3610b8acc9b9b0f0c0f24db39b661e2a6e5c1a50259372643b878a8eef21e43bb4dc783f609f23e9c8770fa537160568dc38eee370643c87589b7f1dfc0e84dbd81ba073c0568dbb9b3e1dfa0b3c07502cd36e6059830c8edf1dbc42c87909b6f04b402f8db58ed236ce43b87409b631e046d7c8790ec936b643e886a845301dc1144d3f80f234fa6d5c73b0f25212e43d884a9b530d0c09d4da78f2602b439d875e84530b5413c422184420074114416980ea05a26d2c1f7046d05a608081689b470bd46d0c0ad0f4e367e43b87569b3b012c0484d9b80b60b64432c1f904851cfe39f88649b33007c019821e9b2f01d40b44d958d8a1c9a6c9c4031b2316cc2944d8f840608143854d8d8af2362e34687149b130d6438c4d879a8200d2414c5f309fa20a43ffc7ff0a351ee643e87b89b0b17c46c1c7fd10f6209a6c0c4ff0a3535fe2d487209afb0c6c119833490df21bc38147ff90ea1ffa6bdc3c10df135e63fd880f90fa203a6bbc6950e2935d60f086109ae71c0c409887510dd35c61b88373064e09da6b7c3cd1adb0c2c18180ca9ad700bc01886269ad316dc04381df0329359e10482d704ed359616a82749ac70b4c13b4d6189fa14626afc1fd03f60dd26aec37106ea356e03b81fb05aa09da6aac4c71aa935661d183709aaf154c2a6810a9a5b0f8c6964d558a8e34da6a9c07909820f8c2324d5181f204726a7c11d005e08923e0c8770f81353605b80c703cd352e2ab8d369a931f646a3c8590edd351632c870a9a8702f406180349a8307f40ff870a9a7f130c2324d3d8de61bec1688d3b8996032a69cc4bd1a6f06dc2f2481b90ee206a0f7c0f9023d07a60f780b303d134d635687209a6703a41e383149a6313543e98d2f90ee1fba696c07909821172695c6050e4134a62fd87209a4f06dc0f385fd0e41349603c83dd08f212e422e4d238d5a34862db87209a3f0b5c13c4d1d889e1a7a419c87b1065346e3568d198b5e1c8268bc6691a1d345627084f30195344e08481649a23141c28480349a1f0804169824a9a1b16f4685c5010b01) (ReplayFast.packedGroup 6 0x3e7c4c986ab1222265c34f86b10e4e0df41c18fa192b60e8c4b84f9f932e3e76038806f1f293e66038806b10a21fb47cc86ad1f3724441c3893c9f3325e47cbc4d308e53e5630b86a09f2713fc2c34f918fb637b46d58df3001608e27c7c07301c6032a7c6c01b043d3a2674486529f17013c0494f8986c60e6a7c3c74f0fa93e1606d80cf01b22f4a7c1c3d71f03105c7bfce8f00c53df626381b10a9a344c2ca81df0bc939660db80eb1cb13dee2a088771a9204d27bcc17700f93dde15d83bd072d3dd601f80d904ba018a7b9c2bb077a1d7c3e383969ee3034c236804501013dbe2d881989edb00fc20b8f6b9d1e01827b4c2cf0782393a7b3c2d10dd612fc3674f6582023ab22ecc5d91ec7142c2cd4f61837204040b14d138b2a344a77fc07d1dfe07427afc1b902753d761de81a11c453d6e0d5833302593d6628585a50b9e166a7abc0fb036205fc0b14f5581aa011423780809ea7058c0b381090b3537ee14081f51bf53d460d983c503d93d2e1688f4a9e9f00c407e80ff08523d36331870a9e971bac18a4f498c4e1c2a7a3c5b50e413d162e986089e870f9c1f2870a9e831f7420a4dc380de0b046e14f3f9b6608e279ec3331c3a1dbc11b448f891e06340494ec9854e3b2279dc85510261602705ce0b04d93ce636387249e6f16f40e84f3585a21c9a799c1f31c9236cc11b4f31870e0452727c0ed1c9d3cbe26384289e5b05bc0e74f2b895220ba794c059037e032a793c60303d93c962e987289e4700e42378f2180c23c7e70f807e9e3b070409d4f1b837e0b3c1e0834307713c6616886e90621347e02c8d1e8ddf1bbc3904f17854a1c8278ac2c31be53c4e2be81529e23070c1dc4f0f8d4a1c82786c363034e052a785c32106e93c2635382b09e0f0b3c0e18e969a77070c69d4f058bde1352781c3d308293c06299813c9d6b06fc02c8eb49dff1d3c3c04efd8026105a77dc33104753be61a4870a9a770b7469d4ef78ece1d4277ace5709a93bce70081d09de318d43854eef8e8a0182776c46f00fd3bae2f781d09dd319742144ee7825e351c00a4ee581ce063c24780929cf320bc3b087410fba39e40314ee38a8204d26dfc82f1b7d3b8628b81169dbf05ac0924e31825e38c40a64edd87b610a276dc025043d3b661ae83b89daf14cc32384289dab0aa43904ed386ba052a113cd41044d3b466d98e849d9f1d140314ecd86620d6a765c3d3082d3b2624880949d8f13c437d4ec585ba3b0e26480ca9d83139c37d4dfb856e37ec1344ebf812a16dc0c94ebd8d52348275dc80f0b013ae607f870a9d330d741dd83b89d1b039c246809487c3063439043df87c20f7c3854e87809a0aa424a80949cdb06a44174e6580be36d46e54e5f8ba61c9272dc1230b6a065272ac37b0229346e02581891a3537ae6f584168eb7016c3ad45c3835e170a71dc4b71c751cf6035873c8f1703443c54e5381c23a52721c0711ca938fe15c8e5e9c7b12b47464dd3833e374a133c06f04cd389606d84d49c4312a471e4df5857638fa6f3c0711cb5353e0388e8690fb12dc2e64879858a39b243bc4af1bcd21d607a8e2490e701ac710487180a2353a437c05d1d3121ae0cf812e90cf067c721485d894e105a42dc06b1cc9216615f8df4829701b40a5408180d60202134c06f04d10536036814c82a701b40a9407d80d601f222ac07108a9053e036814e88a701c4229407f80d601fa238c4d308e109b6037826c88af01c422b426b80de09aa0a8c06d02a1215643a886e908321d4420483590ea20d239ac8730e69202643988088f1321cc3c4476790e61d9a417c8771ca51cbe43b872e8fbf21dc42a47cb90ee1f7a3dfc7cb0f7d1ede3e587b68f4b1f2c3d247978f961e5a416c82f1059205e4178816900720bc40147ed905e1fb2427c867109d210e43388428fd7219c3f5483790ce20da39cc87d0e71212643e8848907b21f441e47c98f922172423c7c9108d20963e48824901b1f2440647f98f921fe23e8c7c90fa1208e411885a908b208c422482190b22082405c85910151e1642c87848e6721e439947cd90f21f323c3c8790f0d1c0e43887028e7321ac38140158e72005239ac73500291cce39980148e5f1cbc00a4e2381ae388a75bc363034e0b041cb4dcb81ee372a759c19d1d65383602d8e0c9acf01dc6b34d6380ee358a6b2c0771ac935563008d5488bb01e422e409980e6026204ac0730129345e02d8d168487016c121445f80f2117a231c07908c5092e02d824a848f016c123424580b60912124c05b049109f603b827c84eb01dc13a427780ee09da13cc07704f109ee03b827a8277016409d414180b205020a1c0590285024e0398092812301cc048409780e6025a09fc059027d04f602c813c9a2701d4689416580ea05920b1c07502c5343e02d8d0e9d6b0b747034e239c46017a759c06d01ea05b40a54e758bde39d2758c4911a553abe35487209a37038c03980930122346c0f34ead80b206cc09d4eab8ae61c523d4c2bb01ba0ef417a479b8f521e6a754c6ad092d38760d383331c3934e63018d388b87170c43dc1350ee21f1c1cd45c38b8621ec1cd4ea780960472752c1b70c02079a714c60103d110a602e84289b4b37943e3c8230f8d1e4e71487928f1f0b140d383631b4a0e6c3c788730f851f9e3e487e68eeb21dc3ba4ea380d6)) (q (ReplayFast.packedGroup 6 0x18f282ac2331d11414e2b98718a0a301e403a85ab0b3d413e0158242a09b15c438c48fb86fa23ea825c4e50c214126358872aa08b1c0c821c8030a313f060398029003201d4674c123032d24de2d2893691f70dec47d4cb38d621c9a657c073003201dc01582250561251e5f8837b128d326e0398077055e0aac3559040992315d42944c8b906e1eca5f8c07300ee0c1c5f84c5f8e3e0aba467c07300ea233a48fc387123d31366268333195d30fe25886c11803208c3af4bbb97fa05bc5c54bad8b4a079a4a1c2131277185c317493780f201d42e8859e925301dc5d6892902de05cc6004929975a01cc03b8b8f02da2eea467c5b103c20652131d045017601e4039801900ee00ac12188cf1cb60f1c1e181e11232322c48f88e118be087c47d8c3f042624ec4a18263126e1c842db85ab125224c42278bcf051e339a49bc937017a02bc03b86a90d4624a427c894709a60bac6744c3f80ee30fa62fc3c700ee317c7e04c8b9cb60f1c65985b50e420e1c62f837b11fd317e00c802b20921aac1124c3f98be30fc1b18c9104a2328261fcc9b187e0ccc6454ced8cfa18ba659c0730052006403b80750246065c38f82af06f60e1c47f494b889e160248cc919129523464438891022222a2467ccb3119e2342659c37f2085313e131844f19da313c1998cb29cb701cc014801900ea396c0c84c5f80e601dc03a8ba918be0a14630504980e601dc03a82ab05620f1c62dc71f0329195e32b870a97e31a9c1574bad80e601dc03a8bad18b605dc5f84f83895a3e0a820c01900560892601c07900ea142c2ed85a2977b410460181731779233e1bd88cea08f00e40308e1f10b524661bd8918a08b00a405c813aa0870e2448f504182da05bc5ca503f85a60804122503d9c8240ee6da812ca0730b348185037809e025281ac20704121c2a819c06f056e1d7a818c1f9048940be25683d7083a3a0422b502d81da13e2815c0e9078e0c32814c4b107ae194420e50278ca2106a812c0f71bb5408e22f84650b52049a810c071095e20ba80fc25d19a1407616281af1be5406e025901981ca0a6404a501783760dac0b1501581d2404e0da80ca8907120c39050118de20f1c187500f81d240360db80caa0170b2c13b500985964022733c27f1ccd402614b900783f609d2802c1b5059e0f141dc458389fe160a7fec0591ff918c630b8630a00711ac2348b96a00306d48004f6b9ed61052800c1ed0ae23ffe1ad87189ffb01742ac4ffb89921c927fcc0eb01c62e727bfc4a71efe106a766c3c31d9937ee34b8dfa9fef00e4235807e9feb1f243d14ff380a2048a7f8c66904953fbe0d280f702953fb616783b89fd7395c26b4fe99c3e01f27f3c0db094a376a770c0471dc13f9603b82d501953f8e6928b9a9fc30b641214fdf8a2e15823b2c5170eca01827eec10706d2176c6cb4fdb81e603dc5c347658eca045a248c491012a1a9c27c4fd9820e365a7ebc7330e853f5602a8fd38c7208927e8c05500691e6e15b82f50f36385a7e7c2b703ea0a041344fcd896a192420b4fcb8dae0bea7e4c54b1f8f06e408081429bbf067c6ef81329f8b06ec1b582d5077135961b58d649f870a9c18bc0e501290c3e18b80b5061d3f0615682af1f7f063476a4fbd873a0c841b74fbb8b6e023c0cc4fb79f6e0f3a7dcc67b0db93ede78386109053157c4144fb58c2a18ba7d9c4fd0abe146a7d8c83d106137e630a8df89f5f16b429441278a161672090c127003604827d6c5051b253eae28285289f4318b47cfc83510993e6e35186fa9cfb039c04a4bb38b4e14142954ba78ffa20cc31686fd0a312666282852e931f1a4431e498782b6065a4c1c5030a5525c60f083ca91af16ac40c4881904e17c240cc15b0b391ffe03680711f2613fc3ff881289ef046c29744eb8c46188401a436586ca1c842758815109e3e7a1b2c365131e16c47cd4301860239f2275c06d00e2235c27d84eb0b0e261a275c99906ca263c7d088d70e4a1b1c364872910322204034806d00e201ac037850f0a161444214898309ee167c22f84eb0c1a06d47c78bb3175e150409e8ba689ef144439286c70d921ca42cc81bb12e2032c0b184f706d618347c78bce92e31b2436380cb122213dc306495b8d92032a488c1df03b2032a46bc99906ca263c7d088190e4225c43538987122216741be838b12b6056c46b4fa180da01c42dd85d10ba6261c4c185010b113e6616e86ce93330d944c7881912e2261c2e887290e4a0b7436784bf132f15ec30449938d9e25fe16e872892f315d4304497186ca263c40c806d00e23e4c2c2858712fe16ec27d8501130615a42aa8609127b10ac294481980da01c42d285ad130e3e4c4bf47bf860e0f321b2cf990e423e64036807100de206442988510f7e1fb440b893d130e16142c38f930b761c044bf87290b6a0e3446b8365070a3e8249ec07100d6169c2d585a912fe235c4bc838507163e8c239847512e224444cc84cf07e20c1c4c986fa9033265c036807100de1a7c35086b10c261bfc39287270b760e347d589870b0a20643df836512b60e8c4b8838112793eae036807100de16ac2c5858f0b1a235c3858c7106fe0d9c4ad49938d22264a7cdc8d7071224f27cccf9913321a9c7cd4fa98af235da7d3c2d71f4b07ec13b4f999f323e7a7d1c07100d63e5a7cfc07100de) (ReplayFast.packedGroup 6 0x1362890c1f3058a08da88fc2970c7244760fd8222a23714142ce50eb87aa11a42294d638402358a7f4c0cf1fd2017a65dccbb04a243aa88cc65f04910126024862b07e9445e0808da8975b0c3435383148307060c5d68164a22b03a40f281ed061a0c542d890daa22701e402c834b1b1e1c2c1f58034a2231c146c7910f859a09126e0c06d01ee06946e0510d8b761e2a84ec6512139442e2db8198a1e305dc87851098302024a883c5ff220b15f42f251038b2e0592880c19f01ba376a87fce170f4240ca87ec3311f8943ee289870aa1f31c241ab50f789021c8287ac1ad21e7150409750f1851e01f2877c38305ed43b639086ed062112762d4849ca1d7093c6514edb802e3b6a873c17721cd43a603781f70e65439e068807ea1cb16d44c150e38b5e3c3a452c04101a22292870c33310cd437e1478080a1bb07dc71c4de9857e37a2799c24f1e65436e3538720a04b030405883149f771f646f68d471be600240974f818c3e18fa77bc7e10f19329e1628e6e914b05dc4524c798ed204b2463c3c303d9230e1eb8452916b069481248a580fe3bdc08b478b8f16432a44fc5790245224e00980051f0122362db8f0e8f17329c2ae878b099e0174013801711861c4c1ac88b51112223c449831b0ae615e422088ab114a0fbc27e87110a321fec40287fd0f6e209c446889f0822134c46386a30df631e431f86130e71223601180170246223c20288bb042a0cbc1c38c0d0be622340e38fba9187230c38b50d98d4618f286bc03f00c243561fa90b18f9a1d0a82ec6150c590f3e18383ce9187030c060805b0d2a1a3446388c12162230c367905ca16342c46814f879f0e01fa869c5ab218943461ac8716a19f0894862c6ab0e41329e3c584cf00ba11146538d89218a1a4c3468d032191329e86288890e2a03040588017004a227434a8693062a231c11290c905e2329a866ce490e8208d441750c5a196362438a90c32189432e44783811139431e3768720a1730c6c8634f6d8a7630f265ec3d31ed932ee6498257197531fe10a8df88f1702fc85c80b103da1e2c38a8675018222744448d770d261a3418a88c71176230417886df10c220cc7da824f116a030c058805b197a31fc27c81cd11060e0c691888ca17b1a4c38a50b9a1721e2c1ac8715217a431434990c9911e222402d8017004a089445d82151929431633a805d00b243142ab84fb0d1a1a4c4448893111e22ec460831b042a431e30a8fb50e1e36b2862c05d00b6016400b80250d2608944558889111e22ec10a8c3d0a76324a861c68d1a0543061288ca7849e329a85fc7cd07e542f63c590b906b2362c681c8891a06224a85dc693044942e63c58718a16f08f43b78134a15f008c00b81229c2b16ac0ad81929a13017402d86c50ce1340e11988c0990f0e34393478b8f161c4c2ae8579190d33ae14b830c990f321c75580c3017e02c40118017024633ac6848d0307461ca41e685e503ce030c05880170b56056c3908491032d36161d183cc912f0dec44b4d09818602fc85783c10bca1ca2681c89706f6223a675c35b195633aa67ac5ab0e4130966128255182d33ae6758381111d33ae490894f86f6253a655c05b00b20ebc1908356990f3aac02e844107de229445a88ab09fa361428c4c79802e009470a835a8f17030c06080bf0162017402d87170d2a15cc21d843d1a0234246818ccb0bca2224128824f007e33d4655831105460a5c1528bdd19d61c8403582bf0b5616342c781e71a0e31e4643846d095a1e2a85ac251049e327a859c61f0cdd42c602d8059074a0d52857c0c3018202c48578311205a35fe3568d7ea15f1bac37890ad8e4e0f0438b4e7b8e8e1f6473d4f7783423dda855c2b91c7142a6398823884171c14384820aa14f041c07e8192a14b09f4851c32106e142862d58198a13f07cc84ec2c70471426e2da8528a133135484bcecf0fe542563309030a127031c05b81eca123080414d8d62a11f1214846c3dd08b9422e15e80d31be542262ca8d96a10f363c12150858afe054a841c1af05920e6a840c1a501ee04d283fc1ad0ebd41f61e1836ea0f7038c0c08090a0f30fac38550778b2e34b2600c2bf04791e8e082855102850bbe0d5813485d301c434b81f705d238e411c88590f2a0bbc3e486bc85d30ba413487a31be21f243ac82f30d790ba617582e918021af283ac1951ede03ec6cb5073898a41c61f5845e927b174c2b486090a0624f42aa506f9a3a41b64278814a0d704f41ab4c1393f626c40888a48981b220c4528111111d2fae6068c130a762faa834c05b048a00ac06546e18e4e1b8438a50678d8a1c92832c6170c59418e2d8860ca0c30e943945059836a3f9282bc215065e1ecc3da8837100618bc37e851a9f431c7c0ca81930096025279fc61f20ad335e3f68838927f185c7d0869a88171acc30c869a87fb0ff420580349233013c04c48a99152416444d48a99232226c454837b127d22a613188a9128f1a4c38b48bf8d66186474448a984c623ec44d8f3f128e02ec015824304661c5c38c843b087a15ec2bc90610d5a22fc45188b91152134c1f88cd6a0c308cc0398077055e0ac416f820d117e3ed441d879704bd417e6588cc90d2e334a82ec6b319a5416e41a8862a0b30dec4704f3f84c6247e33a871691ff3cfc03148fb91f6247c47f50578d0e))) (q (q (ReplayFast.packedGroup 6 0x119c38f806b00de232c46f806d00d6358c40c80c9098a130413b827900660824231815b17562ed43398bae9033118422f803307d2206413d48cb852a11cc34f85f51195237e11087a5177d237600e801f11b709dc064845e8e57194485445f58bea214c233871f00e201ac35586a7132a3e7442887ed08ea0fc44c0838907020dec39588da812f0a54239869f11ba025c073871f01c61834072890b00e201bc47e8cf319de32142f688de91fb02d413c8d851205025e2fa890b124e214c23380950096025c81b871f00da01c4351838711fa24344898f9d1212214440b85871f2613ec29789069227056c2cf490b8e3e026c00080a500e201bc13f86ab0d4e3b5415382a1132a32746738905842a23be17b8ecf0f55237614a84730d3e214c23388dd016e118422f801f120a23644778098920b1a9c042838911b52376429846711ba025c04a801d003e118c22f80c904ee23be47e88ed8e3e23ae0ad859d0e120dd23d2c7a5042a084448648dd8bea214c233871f00e201ac35586a7132a3e7442887ed08ea0fbc1f8898111ba024c1c0837b0e5725d44b088ed08c213141d1872a8beb0e1c2fa48dd803e012c4cc846291b302d405b82770066117a34fc473052a16ec34f482b89960b5c06547a591de085c46e46738ca219cc1b2469f870e17d4429871f00da01c4035869f122a1a8c4868f9d10a21fb440b84750b0a0fbc1f889090f4a241a34fc8530e3e01b4038806b0d561a9c4ca8f9d10a21fb440b84750b0a0fbc1f8898b0f4a26022fac99b0d4e244a239c29510a61c7c036807100de1a7c48585bb125e23ac2c2898908e61fac415838711b22414489815b0ba2264426985f5038e06541508085011631c463984c30921250626985f088e71a7c038892f10a61c7c035847291d71a7c429871f00e201ac40a87eb08e73e8c2398991099e15ec475861092170a54485892e926b0e041bd895092070e041c38902925f1a7c1c0897292170a5434f892d120b0dec4ae48fd86f60e1c47e48cb8712232a475c1e111b30e2446c48cb870e232a46fc38712151a7e1bd838110a60e1c038806f11be1aac48188fd07461ca4475885119661a7a475c5bb00da01c43f688171f46161448585d11211237e1bd838110a601c4035806f120a1a844268851106a1fb440b8fa308e6133c46f88eb12da255c496c3a30e5123b60ad911a91d71c7c4cb48df80da01c42dd858511be162447685d111d52416036807100de1bf430b895912de0e8c39387290d621a7c42887ed102e3e8c2c388df91be2632336c6850e2e1c54336866b05b20d04216864111d307e4121485390a61aac35488e890a7214c4bb86ad070e243246fc5d11309214e42988df120a1a94493c3871229241646f88e9870e241246fc6a70d5a25f2429c38710a61ab44bd8f9d0c2e213441a858911d1214e4898f9d0c2e213441a88dd0b130854676429590a6251414a8589124e1ab446f45898b1224bc49c807100d611cc3f488491f711626497893910a62514496892709a6162449a492d852a214c4a286d90d5a23e44a08f9d0c2e213414688350c5d162626785890e3e24b2497c853128a0a5435588df91f20bac46f492d8ba2265a2c4c853128a0a54038806b00de24bc2c48927125a20543f584730dae213c8a9492d925e454449a914f125615d438f806d00e2161c2c284fb0a0216ec7d7892d0c1210ac2aa4589a2a224d4497914f125615d438f806d00e21aa46c984e51272250427d86091f3a16ec42888170b11453e03680711f262054427914f00da01c47c98815109e1fac4298945052a01ac03784730dae454e68e8940a2a324bc036807122a220548a98f931255454e497806d00e2454440a8d0d125a16142dd858709f61c7c2bc85290aaa10bc38a515190a625143f5884f1f46453e49386a912723ee67ce894090a71c7c036807100d61a943518941124e24e47ce88510fda205c23a83ef07e224ac7dc893510a624bc2c38d0d09f624b4637c56b0a51214e38f89410d4624e47ce88510fda01c403586a5124e11d41f8892b07de1e9628285790a510a56035806f18de251435386a311f2250449c8f9d10a61e9414a821311bd3ee6036807107de0fc4495857522a214a2637c941229e214c3d28fb918de0d927dcd14f1096218446f86b31f71454627d85050b0e24ba637d14f109a20d446f8c6f11f21aac3568939124e185c33e862d07e236344954c6f91be01ac0378c6f052a1c5c10986851271453e038840b1f3a0d9449c86850d561c5c63788f8a1130e943934c6f91be09fc38f807100d601bc8a7835918de214c42887a50fda0a541c58213119a24e4354892708e63e8c267893503c215ec3084c6f80da01c4037869f08163e7435086b106ca24e430986850e4a42b4393866d03860e8c1d38d630486363c637802f2111453e1c18922a29b19e41098fb4a2970b341245149805e006c11247d78fae00040068f6aa28f0cf4123514583f2091a8a1c0d9215145066da8060a0030f0c800513f87a6106289ec2810f5144ee262913985ae1b3a854c893215130060fb8c00a26f0dec1bc89eea26b0144092513387e218c2898c5ad0a5544be5378a4307e2293a896c0ed01d2183a5c1cfb50c5e185c5c1512b8c3e19aa894c375052e35727f4c0391fd1449e82d86dca24b042484451238bde) (ReplayFast.packedGroup 6 0x22064408580a37712e423051a39b5e1f52588cb7507062c4214ad17f238e3af48e5815b0b560a548dd9167234600740178122a37716ac0ad91baa397471c8e4c6931d5645da434c82d10d141ae0ad85ab20d5471e1c3838113b546ee38483290b42130c22f801f22d3048c8d3506b8e1214448b3801d2375359e19083af22d233a4842872720d6359c2a7870a90bf20f442f5189874646228e2c4c308bd0a560ad85ab052a167a8e1c5bb0be1263e351898ea3831b1c27186f2a01707ec80551bf8c3e19028dec4270cd546ae22791aaa3731fac40051a78326065c0718094966b187c385449f95ee2cd2207c5b70d52007c046840f093d0c9e1b8837323720c9c8d351bb8246468259acad707062cd28dcc0750042467a8dbd19106dd469e8d39196a36b01d40159166a3670e0c49051b1827a0d528bbc3a3125a1c9c26585e5017245da8d7d17d089e27fa8d6ce1b0b7a22028a8c461228f130c8a84ad5a28e2b528d5d19d0b0146a656c8383166d469e060827696872b941c18b42a34b41f40cc51a3a2ce064c0cb801d03ba02528d0d18b06e206d40c9519f86e20dcc03b9190a33b16ec496519b80ea01dc1b95199815e02e40f68e5aa32f464401a919582ae459a8c9c0b70bc94646193832900693f9e0388fe6a3130dcc03b9188a31f032405b8310a31b0e8c1e5518b8326065c07181ec8943113c8be449f8942127a8bbc1bd22ed46261d18d711d820dca8b4c321075e45a41ab51878bca132c393518586de359c3855183822e36c40e8518187ba117a637c5030b6a31ba8bfc579217945f62de88811a1945ee0ee83cca2f31a8c3905177818a070c6b84f5f8d523d7a581c38116052bf61c3838115f941ae190836f06e2358c0aa815720d545d603d8196a2e70c841d7837099d30c841d7836e852b16ac46e82950d5233a28b8c3dd08c545be0258090a2db0b3437a516b8c4a1c2a8b4cd6306dd459e1ba837122cb0b5413b4aa7842e2a9a8b1c6a30c3e1a0c31e44f78d4613da888c3210e152c2e2808b0aa0870c841bb4a8ba2222b8a541d065208620e2428ca8310a22a2a541c38107122a0a8b0c3f11dd9456630b8dac9677456459d515f870e2c4a8aec3871629456e1c0838715f545661c18adca2af2ce41c18adaa2ab038c0485153973223b62a08ba090331c7c476881922a31314392514f86423ef41ce83591ac60d3a149c3f10525451e1c18b32a24b0d641a74d5d86361c3c39c4ce98b52437c22c815b11ba167438287091aba0dc432182d5090a103c13b819519d2009482c511f8c26083431f45998b321c2a88cc0c503c944461c18b40a1d70e0c56f4ce9810e33a283cc2d706dd2a0e1c38a82951729fc1c18a8a91d715ec6bb48dd8b5623aa46dc3e920f121461c290ea852b236c46e829510a12bde1c0838715ed21460ad8ce88527213442888350fda44cc1498474a1e30c841ce8370a1d70e2c56948db805e00c446d50e7809a024a37bc4b90ded437e28881610b39426610a8fb4a11712e422f5085875e1ca283ac3f11ac1409e1f184c108bd40561b781bb02c913de34886f28943119425c84a0881b16cc20684f69fe3213441a90649f9703ec08e4f579eae182a5b3c37b16cd2206408888096d70dec5b54fb9828a06527d9c31b065d3e8e1c08b7c9f3f00c47cec01f02453e261f584649eff10ec3044f7b900620e22c3d06d0b0d3de61f583dd0c79082610481fb0c7d3d7e2028f3e9ea306e408081649af334346bc8fb29e9f1a148954f3d9096218436d4f238c2e162277fc0ed06293bb627f8f931af21462772c3b30e513b3e00f8224890f121c39046f7898a1bda764c27d05aa3b0616b87269cf70b5473ad03504f92d7e73a837b07022d7a73acb2706f22cd271ec69512c1265e27289969c6f139c3488405088138ae0d880ca9c4306c47c74e05822226ba317cf9f0c5d370e54a8dc2965710f45954df584020b4c13e4b2b886219c254bc37b134907ae0d881ea951f2a3c1c4837b152d2a3e595837f151d2a561c0838906f62a526e1cdc31bcf0e141bc8a889b872a2c1bf8b229a9f036c84c4cf38b6241d2677c0d11dfd33b60d38dc299cf036c73a4c9d81b6448a648c4c52045321606e90f098e7036c73d4bd180d6422a5e1c0e11f952efe06b81d0976b036c7bf4baf83863f724cdc1ad1ef526661608f88932b0b1479e499189923d3a4c6c4ab1ca5262e06d8e3c93131c1c1b841838362060a4c2c0e91ea1010e02190de930306a4842449181ce12424bec4b5204d25ee06a8eec92ef0b3c80a497581da38da4b6c0411ef125863528ec092bb035479142678582099a4acc0df1c41255e06e8df492a312c46f34945895a353a43ec1af10f924be1618e0490e700e443949278b5a3242489c5ab122524561019146921b015488f490b894a43aa484c2cd2231241e0de9102920b010487348fd85a238aa46fc1b30279236633b8fb491970b6c7f8485b82023d7a429c0e71d91123e071848e8f4b033c42d469f837a4492339c65b222117d60de8d1288e7012c772429591b2237404a409788e60a5404b85f50ce6249c035806f00e22f3c04d8001014a09fc355829f053626545e1890517a119ce04b85f500d601c435386a3052a19cc1108bc28ce71a8c35387a48beb0a54239869f0bea249c351829508e61a7c2fa809710a6)) (q (ReplayFast.packedGroup 6 0xebc393879b05ae137a23ec47d0e410c9e046855d1ffd02360c185b1011a0c9c390848b0d5e15d40c181e10b621db2245c1830aea060c2d8872103c2184424585290e120e8c57e4aff8aae3c742aa46e182b61682206c28f1fd10c9e57f8327030616c43908b0b0dc10c9e57f81830b62023439086af16262bf4384852b0a5210341ff848b064e05fc3084afd830646d43cd836f1d82137e57e84de96272bfc585c3af1ffd137e2d884df1607182430885d512212c0630b869a95ff060c2bb808c920324043904afd804a09da22cc4ff09fa2dd2046c45901192be60ad8a8a92030e8c1e686e50e4d1166480845883bf174c0ef8f2495c7078457c4901830616c44808ae295f316c447b4ae383060c842bd8ffe811b2b8c0464ae984c22bf2571c1830ba63c9484281df8b6215c4826860b03be4002519c57b1b1524060f088f78af6412a42ac57b0e2921366d688d88f370ecc0aa83708c4b0ec4276c6c90e4d02360468459830616c439088eb0d5d023622c81831cd2189427688f7070e02341c08900811b060c2d88f0f1ace46d4734845923ae2cec385861302aa2c4c1d88387109a2c0c1ae8b49011a189c58081f10f35213627f8b0a8f370e045748aff15f20c6c38888550cee1acc744884d10c61b6c58f86dd04661e6a47bc4ed08b2456a276c459030639a4276862583c20e8c1e6836f059609dc0198513162513b658a8459030639a48da85b11e1e475c0a2815516762c4c38583b10c2618945718ad711ee2b9427f8b49011a2b8433b86b3150613b45194625830646d4734845923ae2cec58983b10e1616c478791b30c4a2d0a276c3ef089213b2312c155030611648da8b49011a0e0c5a08b45167d02360c1815509be18948cb808d169a17544888f892216014c2764b4d8e4a418c365891096930f7c1f584ec962b11640c18e69236a475c59d8b1522ad2d1633b86b3050d2cee0aa8513004e0f7c1f484ed10330ec4760836e89db16c426f84990302021c83185d50195137e27684df019511660c191b50b62056c2e8837122ce3b9448987210762009440c8d6908b2032a58dc5b50a55161634d906d0b092c660ad837096030e045804b1587462c4e8c28726961f384c26a479b81c21e6a584c6c520ce1bd478386f2851b203c2c14287851a2184419884b12760a1c58f4afd9fe22c7a41ac2b721fd1c0e34487168c631c4418d8702863345ec06542959ef644ca149cebb1061060e14a818305262c641c38b548527060c1498b1b070e2d5a149c63115fa20d459d861703060a548c483a3125a051439383190b761ac41498b1316122c3c2278a3285272d341c38b4909fe0a4a56ec0ad1042171a41ac63115fa453c8c4815702aa2c52409c67d05e2449c49d4631967645dc57e429395ba2d145a4844f07e2160414988131f2a20d41438630969b457c5a64e69805e46526a5d1870e512cee0ad918915fb060c57e8b3a9a1b0d6c38b4b3b83062cea553c215154d215618d871110a92d4e33e9056969f19d47554b4b8d1a3aaa5a3d15d169d2cde2af90748c5f15cc6bb428d8c2e1b74141828d0c5e2c7e30b869c8307359c0c18b112312056c0ab815522ee2c5609d8b14962f084c4dd4b1587462c14393815b125a348435285b71d5615cc34686cf1d820b441b783cd0e1206046a58433085e354c24c4b11a38e2b62586c6190e1e1acc583c2330ca52c163938afb89961ca222cc5dd08b2167a57bc4c30bc92bd626288db08c92b5626e8e6894673e4c517d06d0d35279e02e8ec2893f00cc28943198b6a15b439086e10d5d060e14a831923120e8c496815b02ae1c9c8bb84cb1d561a3434a86cf0d5e02d4168872103060f3218cc319093e0a544f387150af228cc58649e78d2a1abc39085b50b562c3218cc49f1ace477c14a851513ce1c542ae8a330632471c5a9431986320e048ab431986322de45178b6e9467056c2d5906b22d2235c2d091670bba177c194845f1f3a462a517cafb042e2c4218cc51516662cf458f8b3716720fc430b84fd0e22056c2d5904522d20c648b349e78d2a1abc1ad87210e3216ac21e843b162a2c5c58383f109a6340224fcd67052a279c51787150af2127a517d1df0d2a1abc1ad87210e3216d42ae8b0515ee2d2c5a384d3235d279e8ef8af5145e279c38a8ad50aba113c8e38a3307e243aa519ce190ff646a44078d0c945f28cc51791c7163d28be38a8ad50aba13fc28a857d23ba051451791d707e2185c18c9045238e1c448d44af58cea2b544f3835b0e32157427f8b6d23b52b5657a838115a92bd657a83871665477e1ad9052a3bb113c77683f123b728bc1c189e4a3af459c1ba802f23ad47667a18428a3af00cc2899034a3930fc470c8f7b0c652c461f891331072200c28c84fd16212c5658a838316f12db61f88a82961b2c341c18b72960b2db41c18b0493cf28cc1c189e6a2d3007401791689517064c0ca804b02450a565458295239147562ae90bca393056c8c48ad993de0e0c4ea4a8b9d7a4724545868f0e2e359c1ad4a8b852a2a2c8e48b3a951747245458ad922ad19b630f866c95b32d0c56a844f09a6475c1c18693239a1c548ea8ad8a3af1a4c8e68715166e47562ae917ca3a71ac48e8c5bb0e49473e26585e4a39b1a4c7554c878d62321a8e5c5bd14b12c1e583838316dd2c5e58b838316fd) (q (ReplayFast.packedGroup 6 0x488c12b8e46a4af1c947838726a30703cc0cf9182a4ab16942d881649dc716d47714e7d809a39f2149c4ff0c2e0fc4316844f0525494e0298528a4a314044a545998b320dd2927c6e9227549363548644a49703ec07f859ca49301dc16b91c6975705dc0b68baaa48f0b1411d472b896a1caa7a5c3c71e95435601f83d508da435492249dd851211b44ee5245819e018a57dcafb0d9d490e16b827ca48346a4394523f8b6614c25ffcb8d17df2fbc0b78bfe921f0f4c0fb84b51bd5235646a890f051224a2827d04f01952f361288bcca44700f4911523d84ba019a91dc03d00c148e63c287aca46f363c1225235805e0472919c03900f948c607b812ea45f03dc0a6522da06a09d2915c4c30b2e4232914c57d244f130c8465225833e47c2723ce4705e936ee15d8dba8cb7196c3855091a1221c82911c25700bd48861eb84ad082d487e01c8060a43b12e48c0521b8382050290cc06f056e0a046d15217856e0bea90ac1f304711f463e88754a4271aac31e4eeb81be3baa908c61f0d0a18fa907c20105a6090a906c2cd0629482e0d98192a24f0404893520989820f8c21448478c96427c3ca88470cfd481e7c88417240b00340098e38a4070f748e25201896e12ac2f851ff8d4e0ab28fec5a50ba2167209fc0f9027d46e616d8248a28706fc0a0511b81b223ba886c4a509ad0fae382859d0b420fac8e250c38986117279ec5c7029a1ddc40e4f218db6416c3164ee39a2214a270ac373079a06c48e3469b9e7a1a6a6f0c05520d9359e2ed8d669ac3157c23891b91ac1336e2bf8c648a3b0ae48a1432d90661ff4319832d0a3932ae1b980771a421ab46b84c89836201d40758de098ab1a94356830e98a706140b24c51807603d40b680d7189305348b48060809311a40244c3b922a476261cc1ad0a7241aa602c4b31e052fa6253853b1e05253e03b82d30195253625683d70829252607a819d0299245e2368f20918f17ac0d18bbe915f0404483489f8126007c22f476580761d9244ec1a5025d193e0d68ee2866f169c88d41cd915624cc02e8059122e0734447831b0f161c5438c85bb0e52225c61c88970f160cc4499805d00b630ec2f683370a82430c66d4337871a1e2c388805d00b601646298c49066e315429e87bb1ed221b43468c510c9e09444784897817e02c446341cd922e1e2c2dd87290662223c44f8579039a24b444b41cd926616f445780c1017e02c402e805903da22741dc8e15110630340e68c050a822fa248dc0d900c5245e886891b125a41844a489169237246c644894d1956253a644c3811237246c48b4c3b80ba016461d85411911246e655891aa3f71d1c030489f8046005c44f4c398a7214dc2f58c38a3f30b141cb51f7896a07cc6f551f5a1b6060a4a4c37b129147ce18f8334a3e3035c0e78e019c0201828f7c43b0a5d3f5e7eb8062a3db15cc7fe4b439066212c7da8b1f041a0984156496b8d4e0c1c37a49558c3e017402d8b4292671e2c2dd872912660dec4aa83a3070225aa8f5c2d7206a42926f3c66919ed265e2d78996990b01046424c73894e31ca5e1c2bd178526660d3899891ef16bc47b46e18b561b82069c3811bcd010e069804292db03444b641278b4a049a589c5ab1625086e355821a9f57169c7d54f7381f2237a49ec5ad127938ee1648e3a987f01c461f449b83423dca24cc49b0e3e12626f5c6511bd642728f4c19f20d5479e3c8874700be001411c4f6b98e6351c435801100063daa8f2c30505fe032a4bfc97f0e49478e2b88714a3c320cc31951dd8d9a1c9a8edd0670d8a36543418f070de9475e5848d948c1b175c30651c781d6381a8dac72705ae20641b9810702c9256e363895aa3670f248d7c2d1201d46a61d483a70195465e1d3872705a238228cac4bf0e49462e15982b105fe09f28bbc04f00a60642490c07500e602bc05c8920a2d31ddc3a14f6f83c23dba10dc623043618fa104c20904f9457e0d88d96a2bb06640ca80fb1fe5456e01a8157233d2abe558844f155d455e1bc8ad0824f173c093514f80ea01dc1ba506d80f241b2589c159162509e61658278a267142c38550eb819243aa893c1b9027943fe02a863c9b7303146dc50eb816e0c324bdc04512f509ee0fd827aa16b06ec6cb4f8d805e3e3267dccdf04a233ea836c3dd006941ae079812ea0c70c1c15950578d2e09a2826c3e908b90d4e1a9834f037e04f2825c2d904892a2e6cb8a8a916b150445a4ff186c626fa7cac5ab1f293e76286810a9f2b14440ac8f95238a16827cac5ab0b36167422f81591a851bde37b84609d8733e43854ebb807601825a6cb4d216a323a75cc3531d1b04143854cf9864633e2734c04f1d1936b619f870a9ad315143854d678a16166a5a6c257169933e6192803499ab33e41288cd499ef0b6c12242e9858e0ba25abccf704a2334208cc5b51a2200d408c852a95fb2bf41bc838115552bf657e8aac96ab1c241a74b4da16a32da5a4c05302452d1607e8eb896871a143374b41864a0d3a59fc25d04aa32da2cdc5ab0b3524860f681909237246c1bc8920967702140ca4b159222032c0428cf2962714442ce4b0b85a20c5257ec37b156d244e2d887208d5f235c489850f08bd0c9e0c185b1011a157419381e12095122e1658310864f0c9c046855d0915137e263844489170c848da818319d2) (ReplayFast.packedGroup 6 0x2e4a800c467204d39be0d58b850aa6449a241c3db238a120424147a382861e8c0818f4c9cbb39bc5c247e9894e1fa442b87df1bda1fbc20b8e5307a2119c8e247e9857a1b5c25386c08d7f0d3409d46a182a22e4a17cc00d057a1b5c07084a70ec239743e482f90d7d11d681f8b8e87b3095c5c542f987ae0f4c1ec8013001a038425384750fd22124350828305f20de441a4bc3a002468412e8bc2a34309748d0527f877a2e528d0d001057a1b5c07090eea003192415e86d7094e1e9c3ef86c082a3066c9408b891d5a00c40788103020249fc0a08b87172214cc0d481a717422e546ab83c320022e6439180b5016e3fe45d283b90dae174c2ed835d03d205ac8d085b708ba2e6c4a687d50fb637b43bb88230fe6054435f844f13194a060ce885b170d49fe42d8b87033606740d3814117122e540749000a4fb008436986d5173a2e44167886ea4f719441e984b5083949e61518e68a4ef02140cc4fa18d4a3e8279bcf37076e49da591caeb06fa0e0c59145438a861c2a2a6c54d1b1d49de33491b8a4e7035c0e7512b93be267c08889d4a24714042914aeb87020e1c1bd8aeaa21b44dc50b838113d9425e84b8c2f08da2e7284bc46f08d22e6a823c0db212e2fe279bc5e3195d3c261e98fcc995f13246f38669006610a2656c4a72245190603786409953175479c4ca389562fca64fc1891851326e3458be698af01542084c2b819e411a614c04b024930962348bf90d2e307e3f887e108a9303e198892e97fb014c0924bf988d244325fbc2c704aa1d5a5fac1a51a8e1dec3c2812f1e6e05325f9c0db09b2395c0304bed9c26135a5f3d03f20720ac25ebc4b71ba52f3623f9026978b376c7dd8bc1802210525decb57195a093c6684b5784aa096c6474a2f945e095412e8bc4945f2f345eb49dd967e2d5a069cc2501a6094460e4953820e058a498cc1f19511206240858d244d249602980f9024523863538cae91ab02ec057807300ee0c5415745f789a617da443c07300ee3c22291c44f145e1602010c523017a00b433a80211d5610a2320c2c11bad034e12a825d182d0086291802100f201cc0168029003201dc01580750cea034c86887170e2a36341318375233e10c421681230e0e0f0c1e084990322228c64d88d1043e190446a40d39b1a238444380b9015e01cc014801900ea07b40918191152a034c49248e18cea238248fc931070225a2470cf0b1a1923564ee88d4910f148c05e802d0cea478c51984288e771c1c3354523817602e405780730052006403b802b00ea19d4607891f11c2095439d8c9b175a1c8415887170e2a089488a8e5b023a148c49488d117fe221a494c6750af21c52291c0190052396c08e80af01760c54785807900e601a401580750cea09141a283410c8e44ac8b186eb0a4623444a98929177a2e1c5fb8bf317f22fd45f384ad07ae06ac1609272977b24a41b18bbc925324a44434bbd80e62ef4443495381a6254a39dc8e1123e303c05780bb061a096c12e807900e601a400c8077005601d410f8c29193e32946308ca3178232641228345068212b41eb80cf0c8e31046508417034a0b0439d4bbb97762fb25dbcbb718ae05cc5fe48e1981e239c1c088e0923f247c607835a985302ec057801900560c3410f8c1e981f19d48688c0f04c61c5a60fc25504ba096c6464bb982e62ee2607c3a3233523560398075032201e46078c290c5623545cd49dd80e6400c4ee4c11971618ac5cb49dd80f201cc24c80771822307c5ce89dd18553c2e03b80751e1549d60b781d0a4e703546f75271a33649aa745c8771d162602195c03300620caa354c6a90c79419607280929e8b0fc4832456f8ade3d12937c9eb140e04444d1526d874649ae5f888faa4d303cc0d6812e9f0f05ac7c352678b2e34da66bc38710e511de23b8cd70c65498e3e98806a4c310cc3044319a3ca0c628edce8f1299475e0f0860aa367179c27c518d891a3e2a7c3c0d5129a11ac7c34f79835641aa710c0db1c8117862f08f389a3b13d437d4b0781ce18422c3c585089e347437e85868b0b113c2c24a538e1e2c1a27bc68f0d4613dc92b86f4945b46e48a586f493c7451c7bc845e935f06dc49648b987462c1439488b90e4d24ce1b685f5230922e68d9918c902703ec483469d810a0aca337d1db0cde298c4e591d714a626bc34e8a670d9a1b2c35888b914d219bc53189cb0cfa24cc49d8831106621244308b1f04c2204c36e8a2d05be0e8c1e682af1c420dca4d7c9e3030626ba34ec7270d3a497c1ad83a323b51a763378a631396475c4fc8a67117229a43378a63139619f430b893b106221241bd8a21075e33a41308cb30d39497e346871687d30fa42c9846495070e8c1e44a5394a61ab492f4a538cde298c51d8d8d148e0fc445c8a691696294c931926109fa19bc5318a8314cd49961a4813aa4c715746c552618cfa272a4d7c38b135d475e10a89f89173497c45c89330d4e1a2c8eb466f8d0e42f438b866d0d9a497c30f86ab043618f4216866f13f2090c1c08359145919b63368726a4bf278c1c389f8a3b727e41bd8a208d071b1434186a323b61bca8d7c4cb235d178e2f18728a4bb142c82651f3846647ca660c3e1092a1aac81b4ca9998209441278ca89983325c12b8cc0a4b7036412e86d9242d074e2f681d2a4b3036415b80ac9c8f))))) (q (q (q (ReplayFast.packedGroup 6 0xb642a08ba1038607c432388ed174a12d497e916b173604ac5ce8ff901da2e245c882571ba545ae05b820307d245aa97ecb8b170a15045d081f10056009406584bd09862e745cd812b87ae00f4731898b0faa04ac39948ed84022e3c0fc8b8b0056009497e86690f0e23b45cc52fd8a6600cc97c92db17314bee1008b8f03f22e2c2998033005600941618ba525ee34ec5d08541173219a497cc4c908514bde1618ba5056e2e443c392caa54b4a9432391b8828706fc0a152a5813e4bdc5c88865254a2e2a97bc2b725e54a4601092f5172a4bdc9488b8ea5eb0aec16492f4a5ef0adc16192f597222e9407684bf1ced4bce9078b8ea5e3130c5d052ef859a40e412492b117154bb60748d1ea5d712941ea8454a5d3002409652e78db22fe2423cb8b1822211a762c0210c9a192c5cc8ec517494b9632382d3171e0b345c882db174a0ad481992b3104637b436086d517461984971c41b17314b863e486c0a16f06ac19990b71be637fc701800f047942de004800b216d4b7e16c928517194b7615a82cd059e2e345ca81f706661dbe11e876f21010ba625882e8a42b093c90a52d7877a20bc3bf875f0f8e0cc41a28f771d6e2e141ae8b871bae49cc07892b6a5a7067c0d08db3970a2ed61a68b948f0f07d410686691732197c5d18647019a02dc01e825b00c63e0c3a087430e922e6c5da87870f5e2e4415b828104320bdc60886d907ba2e7423c845e976b03b45ce8bb5094e12ac5cc866917492ed60748b8901da2e7406680b3007a191c0378db317322ed429992d305820b0c5ca8ba50cca4b5c5c292db8a824b663918ba0a5af0d340a192d582063a32969cdd3105e2e140ce81a1170e2e541a68fc69b6703a45c480ed173a00f494c8647041a1d043a4874b1b9221143fc8db3171a19a43308ba51746096c369867f193a3044967c42d173d36ce0fa82bf049e08e23d1c03d01da2e7406680b30156129425384a909562e6c5cc8ba1174a154c90487a30cd20cc49588b8d046e36cc03152cb81d22e240768b9d019a02d49658b8d259e4b3412252d19b6a04ca967c0cd01da2e740748b8925962e3405a92d117324b3c12252d181d22e240cf806f01da2e740668f6b0a8248ec5d087410e8a20bc95982c3254e2e52967c0cd01da2e740748b8925962e3410182050066067c05b84290a8614cc2a68b9f24762e842f787411036172a966c4a5094e12a45cd8b991742153490452cb80de067c15f824f1ba6329c25484ab172a4a9c5d052c982762e1274cc2b70502391c74c8e16a58f14cc2a092a09ecb06b40d481a3170a2e1c7b28b88a58b1f4c9478d171a1e2e64323841aa587154c5d04d2f895234ba960c0cd173a10cc91e8ba29cf70dac34f8e7aa57f0dac6fa52bd9726373c5c552bb8da20c3a95cc35d256f05ac0b152b583420aec41752b380de0b046f94e8385720afc5c88e83171d4ac61278b93068a2e327e8c3df1fa14abe02d922300be2e2c01b81f9007e00d41ef8b96a55b2e4c955c34517094aa636b92a78e462e92484c1c102791e765c8825701c20af436b903f05ee0a045c742f985f213622eccff904ae166601e9298847f08fc101820103f20aac158836f0b3203a41e28bac8b3308040fc82b10d5a1c7c101837505562e3c11f82410c8e00cc017802b00b606640b2857d0b322e740768e972116413c5d08b9b0bb212fc0a18ba5170a1a5c2a0902e8b33080c1008375005e07e4158871f033205945c4827f171e0904323835d03e2129c06f8599174a0b0c3ce4599840207e41558b8b0482191c101820512122e8c2cc8b9b254b096c01e8f82a5470f045c9479d80de385c3ce8df11bda1d6420d819f0a664a860a18b84a53f12ac5d248ed9a7623b294ecd3317254a6e1e38b92a533036c031529781c21b6426c459185ae131489d845f08c200cc2c890db04ed4a56140824d05ed3fd69428b8d03f203843ef87ef10ae37b441184b509b20be4323903f20622e3c16c9033172a06ac5c282470fd30d145c942f9896a2174731841b05f22e6c2e087e9174109a616182691fea1af2949c4c307d14a46907928f86822e4a86ec06f21b94a36198928b971e3f145c3528980de01c45c78b9b09723f92943c651096a37b4701841700264272942c0e1058e09443955283972e487623c921ca50306dc5d051a18b2e1182761c5971aa51aee32582531bd21e543e486bb0d2e2e6c7618d5291df1b5412982b903e200140fb8b8f05aa09dc13f88ee8d771b5432582b90d75459615c8e391b4207c40fb827f22ca2e3a5fbc64b0cc62fda761c2530336394c26791a11ff22e240ce81a31d854686260805d0c96094c7f28b8f1bd237243a0902708f23dd45cb4e53973a2f0c5cc8d532342394c5ca51a1835e069c761cba10b2e2e1a729cb9d17862e641f1805d0c9602a40cd8021057246845c381a503522e145d085530b26163409e814100360cc4761823b0f2a0fac3fc84671ca546862cb8ba1035a2e1488bd117172523fe5c480ef034234ec5ca46638002002c47f44218c8e0174334865d171a2e8c15c825300421b3472c8b9d090610845cd448380e212943ab44218cba2e8c3348b8d04a6191c0db8723172a10845c2848306662e5c9238db31ee9108621084270042094c331864700ba1e8c19892471b921d040318037027a04147614ecd9d9a) (ReplayFast.packedGroup 6 0x21ac257853324122e6a79bc0a1015601245c6819b018e16ec2578b9b07c6482472e81b920452f5e0cd81bf0376070c5c28fdb21e62e82094c1b3036204a2120c1bf037604a69858b84809304a402481b31712035c0e08ba103722e1c0df8b950482066c05980c500be1d043a487450f321ebc5eb8243241e07c40fc8b8f171644f49598267172212dc254827f06222e943758b9c97af1fa402441298092031405f80b9007a00fc5c58b9703f2090c1a581371fa101261208b851e6e2e940248bd7025140f69478b949fe319841224049970a09040cd812901ae012481e81331e97351c3a380669e6f4c8479b8b891e964a0279bcb8500923cdc5cf4f4b83f22e2c01e8201171e01bc1018241033602cc5c481b1036a2e1c1bb8b9517260d8c16088ed1e962e74762c0db1c7712a46e848ed971e2e2c5c882ab05022a82094cb89036a2e540db8ba103622e1c0628129048a090c990864706622e946e584b705921dc498187c71046036471d4129971206d45ca81b1170e090410182011fe22e3a024c24101ae04a45d2932103f208045c58b8f007a017c3a087490ed21ebc4768b95009244f498e48ed833606ec4768fdb025d04a606b824103364c5c5eb92cd0002000c01e8dd717160af4161812917223b145c752cd84822f5c06b819b259a017c004903aa59b09040cd80d717ae39946e88b87059206ec5ca503d8a6609040628b9f0a7214ec5d08b99037a06dc9848caf170e2e245d18ba501ae42545eb8e65007a2e2a815c1bd0e512bd625a8ba48483066c0628af5174609048188245207e09245c5931f171e0cc412b92b1174a01bc1618b91170a2e4c99183411c9e40f45ce8b89259a036c0d88fdb1bad090657a8ba3033602cc06286470cbe19845d28b99096a40ac5c281bf037206cc5ca8b8717120b2403680d7197a1d643af8b971be2208c36086d10482090c90781f1171e099c13f82eb06222e42120c0bf01720904958834b026e3f445c5502b95ea2e8c32f8ba50cc22e6425a932520562e840e181b726354c9657a8ba30166031412181f91716095c5c88ea126472e4c12b8b91078e0f0498dd03d171140ae5cc85410c8e066c198931a95eb066c062930904b609745d08b8b17262e44474834506820cf41988b85172a01245c481b120562e1c7ed82971b962e3c3b5877106c61ddc3e3898102a6420c5cd857d15ea2e92990c0c5048a197c5d18de71732090c198864703364c245d084b30fd22e142a0931aa61307040e181b7170a01245c4513fa27e2e5a79bc19b03f22e2c01e931f1e6e2e540da81bf0376070c5c48b851fb62e8406b853900be36d40974f3783f24c7c1008b8f04060e3479b8b8903622e1c7f8c3771fe13cde1008b8f05820e340fc931f00de2e2c01e819b01ae017c6e887490f5e44f45c88f3726122e845d181c100922e1279bc4b31e6e2e6298fcb8b04b6095c98ecba326122e4298dc1330ee61f7498953198a6e30142e588210fb14c5e25a84ab173210c45ce4e3b9c762e4298ac43117314c4e2a0841aa62326645c74bd786620314121920f03f22e3c5c5806f05862f5c198920f171e0b0c03780c5048607e45c582490092374c5d184b50cc22e6281ec0491746035c5ca819b018a40f419888e9241e09245c58b8f0cc2197c5cc8ba5096a4c3e9598745247540f60248ba301ae2e5406380c502522e2c12b8b9117264c245d282c9207a2e643308245207e30ec5c785330a9a01bc5d084b71bbd4c2606380c50dd24c0632f86cea07b066c16484b5207a15045d081bd170e3f6c97fc06d1bad40f67dd8ddf00de3f8e0068b8f083a191c81f412980922e8c06b80c503f242548188b990c8e197c5d284b5197a3f545cb404981ae2e540cd80c5017e02e40948ba52612012412d8b8b172607e4474903926020cf419886470cca2e6438592ff174206f45c38fdb1b9640f43b98d47172e1f743a38fd100c21444003885d082e2e742568fe280934c240948ba501ae2e540cd80c7018a01241988865171600f48dc8243241e017c3238669171e1d146c78b9925663e0c2598b9b07d22e82024c129174a035c0cd930f171600f4732805f170e1d043a181bd0ed21f345d08133025a14cc2a0853900222e645cf8669085a48242188b97173601245ce530f82522e9406b8b9526022e6497f806717421d040de930d8ed24c2e6e58b86a6132e540cd80c517220aec72383311b49391e5ca83bd0576035c4748b8b1c8e09fc1408b8f040209da824d223171504a606b8129170e06f48245307a41e01bc5c74da581ae0ef412e8da507314c06062866920614bfe06b819b016603142a084b30fae3dac16482bb05822e745d28b91171e1bac0e2c297062104a6980819b00da04a45cc8649096a1cdc981825b03f22e2a094c1c7025205140e2806d2602031c97f81f91716096c6e98d8f09620fa45cd52ff81ee4c04062930309562e7497f819b018a23a4198903d260b10ac5cb530381ee01b40cd80c50eb54c06062809f05860b2415e8b8f172a2e4410081bf03762e145c38ec525ff2e2c01e825b1cca4bf619882429d8b21941d690088d77017401080cb1fca0b641678b8f171a2e4403781f71d8a036435d90aaa5f70b1c25186c08d7f00bc0df86bea2d7036c6e84bd7836a070c5c48bd7174104ae1008b8f00de07e45c58b8525f6)) (q (ReplayFast.packedGroup 6 0x17bc06d8241174212a40d18959252e135436b8ba308ce2e94696865d0afa482429985c684832e5c2f7824111fe2e9401f86d7194509062f780db17461b6412048ff8bde071c06d84cf00ba0b7c21780ef172e39043a3874b0f0a1fe48a0807911fe34ec93f81d4a283036c2678b9b212e129426a4e0785a2381a808c0d700c1243e20986b101da01245c68671121e093c5c98b8b20220f1c82bc2a51a5607b2487c6b1082619c43788b8d0c8e2e4c6999011059609fc5c78859121e1a5c5cb921d1735303e3ca8dc90fba1d0420b800700c92cd659a81af03462e545c492a3181d3a6e74d8b92981f0b3c0249114966b036c25a82c300de02b441787611a8e1d043ee8b35181e19445c6903922962e2c198803d00c64bbc5c285411782193a607c06f058612d459a80db0ebe36ac3b087dd00921cdc989841b170a14cc9778b8d181e050259ac0db0ec21f7402486470e6e4c4c20d8b850a6604f40a08325020a4ac459a9149171540061668311062a129c2618da11736398c3ed882320022e3c16186c38d2e1b0a800c4c31736398c3ee874b01b60a5c907820105362e2c8c5803d073a018c5ca92b105922e140d5898a9f772e3c0f88ef58586415a6d0c6471b422e34166914b062a0d645c94da18c8e19445d284cb18230b443674bf5858a01645c281ab066640941dd83990f861f146ee92e9015921e603782811b4106fe7dd8414825336ac600404982522e7406d8879173201245c681bf09522e840e081c3037a2e145ca8b8706664a046e582551a8e2e8c3a3920689b739045cb4241a002136a0dfc129173a036c0248b8d037e01b40008009170e06e40dd8b85172a45047ad41bf98222e240948b9d01b609040248b8d03363bd45d1825525021d5c5d082c5172a06fc0dd8b85170e3f6c033874702e22fd277acc11171204a45ce80db10f22e640248b8d26062e9432e842f172e4c2c16282bf05722e545c78b910386493c5d08e41212e17b477a530b90f22e642178b9702522e7406d819b261337cc3a28e40a60704a45ce80db10f22e640248b8d03360b1c6f98745240f3904811c42f172d30460948b9d01b601245c6819b036606c40da9023170922760fd829704ed090644e8049171a0b1411a8231172a3d2c120489d8c8e21e45cc8049171a481c5cf9303172e10bc5d18255113a0004608530380922e340cd803f1c8230443a082330ed220bc0368009170e04b40dc8b84a40f21e45cc8049171a066c21a842d17462e5c12a803f1ba201c40368b9b170e48240dd85e290f304a45ce8049171a066c2538879170a06fc0dc81c103662e545c38ba117120b1403685ed01be37cc056882f1bda1f143f78d2f09aa1b449038537173e4c0c5d293090c8e19345d1843b172e00fc84b8dd1227608cc9885309a152105c12a83d3174610ec5cb530382522e740248b8d10f22e140d98b8901be129c0dc8b8700da066c0df8b95058a37cc3a28ded0ca237566ea8060a5ff00fc5cb520780922e3443c8b85037e2e54162819b03722e1c0368129173a06cc5c480df03822e8425380ad10423cde2f685ca90f304a45ce84a700922e340cd88791712037c79b85411742070c0de9023972a2e1c7ed82c506664bfa79bc129173a21e45c48e1d894e037c7b5487982522e742538049171a06c40db81b5170e2e845ca80db0a8221e24cacddd0f063bac1c281d4825304a45d18995172a06d40df81bb03862e245c28fdb1742035c21c8433172e2e6401f914121e926560948ba300922e340cd80c5058a26545c281b9038206cc5c38ba1171201b406b8e1d1722408c903877f1e6d481e0cd882f23cf12cc89ec4331731408e1dd8e4e9c3b26545c281b31712035c0e08ba102522e8c0248b8d033609441de8e1d1e6f07542f5843d173d38764ca8b8503662e2406b81b9170e01b40e08ba100922e34162819b0efe1e1441791e70966191c79b8b98932b01245c683330336265470e8133170e06f45d085390a824c545cf499580922e3419982c502522e8c0cd80c50ee21f1c6d5899504a22e447278bd787760e624cac049171a0ccc0948ba30336031465391211d0a03645c58b8f17221a0614b8974825301245c682550d02035c5c481b3036206d45c28b87172a0ccc09489951a8e00143a380648d03408c0248b8d04aa066c3408b990c9a481c1628b951e962f5a44ec049171a0954940889d17411a063408b9b00e201245c6825525022e848118431173e227603387410e8a1da480e8b95037e06ec5c28b870a723f6c44e468180922e3412a92812046066c2158b9700ce00fc3a087490eea21145fb8ba518220afc15c8b8f17221a047b34c1180922e340cd8dd100da2e1c0dc81bb22792fde12a82c717ed1a06323842b204e354c23d930303f6304434053038afa066c062827d06ba057c5c3859d02a61c2407b8371037e2e12811c049171a09540509281174212cc5cc9023259b1d04033528180922e340cd81c103862e146538b94a27b39745ca50239b921dd43b480ab00922e3481186471bd208e411d8b8f03e2003c89e8b8506662e540da81c317122e84435853908622e7a89ec19b018e03140dc81c1170e2e842578b9b07c643ce13e8f1388ca0d7478950238ed202840248b8d0336408c5ca8f37174207046538b84a04706d40df81bb03862e245c28fdb1742) (q (ReplayFast.packedGroup 6 0x3c4018836321ba4c9e0a984ad264b15f498ac465173533b601881cb0f3e04045c3806d0e6a069c3c38b8d020600a40118049019613bc3af87a1071a03c40179315171e07dc676838b04cd4c8e5cd898106c64c7a990c46508be16a42ce44ef89de2e8425984af17322e6c648cc9125f113be3f28b99094e2e7427784ad173513be36784ef23891f962a992f88f5b072c3cf8101170e069c036810502061cd4011802900921d1c05684a301961f945d087ad094e12945cc8b9b0aa63d3490447ad8206072c3a38101170e069c03687350f0e2e343cf80ad0052008c02484a301961f945d087ad0f220e340178b9d1ff23a5c5c48b91077a094417d86d10d9e191c6f4931e8fcb12a42598b9d173203b49608b908f3f008c0148049019a036c06584bf1739072e0808b87034e0e3408180f1004600a40178049174a1e7c06680db01962e7425d84bd09722e645d08b9b0afe072c3f28945263f4c545c741cb81b62e7425e8ba109722e6c2bf80a10ef620840a685c902d6179c0e58d4d17114c760818101096e12d42588ba117322e6c6ab92088f3f2e940808b87034e0e343c38b8d00da040c39a80f1006200bc98a8b8f03ee0d8c3cf826d0d2e2e6c98d80ad0ef6054c2be8d3f0e594c6e01880230052012425184ab08be2b545ce479f80da1cd4078879f1be21dec3ac8153096a12c42be8b99262f354c5cd531586e209f23c3c7e90f0d199e333870aa617260493fc35d04f947ae3328ba5096a191c03686a10e6d45a65ce80ed247a2e42852c02f04891e1e01782428e6b1cd415a802f04861cd43c38ba5059240f2724d16902691e1e39a82b501e200bc3c384c9099613145cc8ba1173639241258331214a2e142a0864f22d335244a650a5805e1cd415a8e4904960404082834d172a47ac93f4e498d961e1e39a82b5004600a401780490196392413e8b8f05822e5412287872579392601482b500461cd4018801b005e464472482450ccb19943854e49806200a4011801b23220d7439a82b501e200bc082851102122e142328b8717363924323866917320dc474592d89c93092c1d790a520851cd604f82b501e200c400d8023005200bc0248b8d058e0b1415c82bf174a2e545c88b8f1d062e7439a897717124c2c1ae919106d62e1c13b912906022e2c39186cf007a093c5d085ed262a14442328b9b1c9245a44c053158c8e02ac04f870b1e9a2e647c18d4f1736119c839530b971a0ad415f8b8f005e09f239acb8d057e2e3c15a802f04fa0b1c5d284c5173613245cc83d709962e8401182bf171e0ae45c882c5172a02940788031003600a41ae919106d62e1c4c0877922522e2c0f9803d0e693a0e1638ba5009212fc741530990421732981c0a7035e05441a18b94a5f717a425480db0ff2209426a84671a5a15f488b85c6a5df17a425480db25f62e449778ba3085e2e5c72091170e821d2c40d87f90b8e38942be84671a594bbe06d92ef2476019c5c5825520722e32977c4a925dd4bee2f484a901b64bec5cb842f174648f472b9296a22f06b40d481af170a2e1c88b8b94a5f717a425480db1c824bbe3a0874b10361fe471284671a5a15f42e2529d809204f271dc4a901b64c222a1c13d1709080e35f854d1742080c1028543173e17a45d28201171e10bc5cb8c1f1aa6142c6c74c1f8956133c5cd909722821a5c1ea8c1e8d7f00cc214920925f2128c2638b9b174a2e84038929d171a08045c786970d7e10d42178b9f172e400c2f483d5183e389235fc201171e0b0c0fc8b8b1742036c5d1825b007a38ec0d681af170a1afc5ca529d898e2e8425181f1253a2e8c36992caa5d3068c69752cb8c960b1c12a82390f2a1f2497d529d886a10bc5cf8b97200617a41ea803f1c4a353c3f8824f0fc22e2c22a81fb25031a5c5c7476f858e1504328876ea09312ac25a84b1173a2e645cd807910dd3696168895b01960c54265906087332e240cf8331019a02bc5c882db009203bc5c98341172a4bd41de8da507322e8c3e1865f0e8a40c48244e23833e03c40018fdb256e388a93fc2c1171d32be0d5874501b64acc5c787410fa60024008882f058a2e3481f86470cd221745cc44758356036c889918b0e821d143e98769026604b42998009002243a45d28caf1732129c42e92b30c8e11d28c5c0db00c1444e0d580db0002001c001803d025a2e2c3b98ddd20721f74323885d173219a45d290e989560b246f94e8d972a06bc0d08ba1171203a47464f05971e01bc5ca87410e8a20bc80e8ba117263a365ca81ab170a069c5c3810103422e240248151078e0cfc09e81ed06de173c6cb4cad8e821f4c3a18f69086610e45ca8b99172e0b141e98681171e07dc87480f1195a0b445d284b50ca2105a656c681171e3da45ca86f10e8e1e143a087990092393c4ba8d33077609fc5c48e1704ce06841ae8b87256e073a340c2cb0d01246e128891a91ff01e426188ff174a2e645cb8049195a191c3288b8d20720b3473b8b8b00ae40fc8a58245171e00bc96583e922262e12656c4a701b632f247fcb99172e133c16884410dd223fc651d29d171123fe37484a701b623fc3238cbc91ff129c06d913b0e462e3c5ca806f03420b049844241904a1f745cb80db009209045cc84a7195a2fa47818f050dae2e14299853708ce2e945d09073027a486c1928e8c8483) (ReplayFast.packedGroup 6 0x2e9416882dd05ae2e445ca8b8f01b20d8c129826d17321f945d08c91173626042578dc485f707b45c4426d839604e45d282db171a0bec16b8b8f03ee1cd400d82d11722094411c864d174604045c382dd172a0d8c081837704ee0414078802f11da09b40a9877d0f42099c13f8ef1044509b60e58139174a0b6c5c682d117221cd406c827702022e1c036857d04da1d0c3ac84ad094e2e6c5ce891b1a4a4bfa136c57d039604e45d282d105ba040c08082d706ee2e1c5ca8b8f06c6006c5c882db171a094447682fb03ee1cd411c864d17460324018802f1be21f34133826d04fe088c23286290c722e6c5cb83d7089e00fc1fa42fb839604e45d28101170e0b745ca82d7171e0d8c1688b9101b209dc064806d0e6a03c4018878d1c061ddc9938df284a7072c09c8ba505b62e3416b8b8f03ee0b445c880d905ba2e540648101170e041408187350c8e3d3432b8b991746094c9948793047104e613b81cb02022e1c036810502061cd409c8b9105960b345c78b8d05f61e3427786471bd209545d186351a8a2e6231ac4b50eb2036c06b8b9d121e2e22277c1cb02722e441668b8d02022e1c1678b9505962e3c1b1810306ee13bc5cc8651144913be0e581391722040416781030d62032401884291aae1cb217dc101170e072c09c8b91059e2e541658b8f06c60b345c681f704ee032439a80f1006237c43bb826d02a61a5c9924139839603240828103006200bc17d8b8d09de2e6433384290272091a277c2fb171a03640178103020a13bc5c98101170e040c0828735005e0d148f5824689df09745d18b93068a196c12342fb84a2036417d8ba1096e09dc0808b8700da1cd46f98ded0ebe36ac02484ef1732194484e8dd900260cc420e8533028113be13b8101170e01b439a8dd117ee00fc1afd02317450bee06c8735003600bc17d84ab096a4c745ce8b990c8e10ac2198b9717461b547ba88470e921ebc42282f71cce19fa17dc0d904ee04045c3806d0e6a37cc0e580c900620bec9438b9885f7154c21486470ead09de0e580c9016a04045c3810502061cd401880230052027405481a9033a069c5d08b89172a34ec4bb82d9174a2e445c6825104ee1cac5cc427780921aec2a98ba31a8a10a20e5c101170e04140818031004600a40248787171a1eb4065827705f62e941af8b9b09de2e643d38b8901d64bb45c881cb03522e842a984291ca635145d141cb8052008c02487ad01961e9c5c48ff905f62e949768b910dae12ac13b80cd03962e543c38b8d02022e1c036863522c91e9e1af8b9b05f62e9498d8101170e067431a835f173609dc014802300921eb406580cd0f0e2e34036873501e200c401780ad0ef643748798b8e8c6b13bc5cc835f17360bec5d28787171a04045c3806d02061cd4323864b24122e8c6ab842f08662e845cb8e3b173913be17d8ba504ee00a401180490f5a032c3c38b8d0e6a13ba1afc2fb174a09dc014802300921eb40658787171a1cd41af8b9909df0334395435f85f62e9425882770052008c02487ad019603340e58b950f0e2e340808b87020a040c39a803106be10a4323870b0cb22e8c93e8c3f0d82067442b8b891c064bb411c88ef17210d7e17d8ba5096200a401180490f5a032c0668101170e01b408187350a66355c5d081a90afe4c2405642fb84ee00a401180490f5a032c06681cb172a1e1c5c68101170e01b4082873501e200c40178723174206a49908b9b095e4084056875f0f4e1dec6d5898106ba09f45c790dd1d0a191c19886cf07721b441dd8d6d05f62e4213bc029004601243d680cb019a072c5ca8787171a04045c3806d0e6a09545d18277173210bc2198b97173a00fc1288b9112ee2e240ce90111c761d045d0882f0e464a7a13bc029004601243d680cb019a072c5ca8787171a04045c3806d0e6a03c40188277174a194412884b5172225dc0768b89173a06745c980ad13163c6c3bd8f13173509de0148787171a1eb412a8ba300460124065835f171e040c0828657006200bc38582770d9e189c18486a70c6a0aca1afc0310202040c08287ad0052008c02480cb0f0e2e3412a8ba30cae13bc06681cb172a2e1c036873501e21c8c5d081a9015a1dec1af9321173526161a18b928f5b072c5ca8787171a040408189850f5a2b241288b9117260dd478d4ac9930a1eb45c78101170e04147308b99098e13042648ba10b462e6c5d2857f0d2e2b22730c787171a26143d68b8f094604045c3806d0e6a03c47308ba5099613145d08b9b035202b43bd835f86be2602730c1f7094604045c38735213a19443ca90dd0fba06a47308ba107ae43de2618b9a930b072c5ca80db173a036406b8b91171213844c24ced84aa2e4c7b48ba28f5b128c0e58b950e6a1eb45c98151868605423d6c4a30f0e2e340808b8700da1cd40568df30ef637b43d68ba519da13045cc86511cc20f4c5cb80f1006200bc13e827706ba054c2be84630d5a43da730c4a3082d33b60808b8700da1cd42518787171a02b43bd87ad174a37cc6f680f1005e2e6c13e835d13022e842638b990ca239823d6c0f1005e132c2628ba126162e6a0e5c101170e040c078802f071a072c3d6877b19da132c2629323174133b63d6877b03961e7c0808b87071a1e1c5c68105020600bc67686471e9a195c5cc8ba304aa4c7c994c1a70e6a)))) (q (q (ReplayFast.packedGroup 6 0xfa6169931085d304c45cc8ba5096a04e45c281a500da1cd40788031005e0cc42108b9101b2090c90787590ebe03245c7877710460d8c0a9857d08ca1b0c5cd410b972a05140988b9902722e140118029009219d408582db0f3e0ba425184a701962e747fc916901da2e243a08b910ed2372c1988e4685d304e409881450cea042c16d879f170a069403687350ebe1f1c174899907362e3c136c35d1be9042e39d866b0e0a042a129c4bb173904c6136864702620cc409c8b850e6a008c0148253171a0ccc5ca8b9307d202740d6819f034a2e845c48b87098e0f0c7e28977171e2e440fb8251047219666e492cc87d304e45c2813104a62e345c98333172a0fa4136864706621cd4018801b004600a4024838f0f262e441e083b92322196c12a824f17462e2c32c870b021244a232dc02902722e140988333172a1cd4136864707d20e3c198804917261e4c5c883c110de2e7406d90dd0cb62e3a3c9c3e904da191c39a80d904a2198c3ab465b9f8a2e1c0368756871f0b3c16a8b91171e036412890dc84a70fa41368131066204e45c2802f0cd21984706920f04862e945d18b91171e0b6436a80d904ba2e540d5825320660e3c3d7921687d3128c0988139170a196c5ce84a5095612a45cd8ba517420fa45c6877d86661cb63918b948cb710c42e1c4330e29114609c8b85004600a4024877c84db04e45c280f1006209b421485330cb62e742e180a9014204bc6da84508b8700c4136865b173a10ac5cb803f027210cc5d184290a662e140788023005201243968ba1035a04bc2e18d47019a03643a380cb17220194166825517191cb632d8b9d04da04c409c8b85004600a4024872d17221df678380ed172a39dc1998b8c8e5b09b432d8b9d08662e8c09c8b85004600a402480d904ba170c0cf81ab17122e547fc8d3b0d762e9232dc26d02722e1439a80230052133c06d865b17421cb4054819f035606945c48b95170e25dc5c88e7b171e1df42178b971c821d2c3fc92a909ae119c83b90968f0f00fc06d904709ae2e6c23390768efb036c5d1923d0db209743a487af21de496a396c03104da10a409c80db0a662e1439a80f1025e170c7f38d4717361d1c1f48e4100ce2e345cb82550cfd196e06d8139170a06b425485c3806209b4214853309b704e45c2873501e204bc2e18dda84db04e45c2873501e2128c26384c109762e845cd8b9d035a01c406d8ddb09762e7406d8139170a128c2638ba1035a1cd42608b9b00e220bc3a08539173e10b426d413182722e1439a80f10262128c26384c1097613245d08b9b173a2e940d6807101b61d846ff87f90a722e7c2168435172e2e8c3698bf8826304c46a387470cb62e341368b9106bf0364720923d06bd19fe2178ba288a310ac26d43e9827200bc25584a9174a2e8446583251d860fa4085426d805e012413682cd08a1196e0988d470e8e1dc46d587350c6a196c5c880a104d9196e39a827704aa481c5d1427784ee018a31ac251123609de0028236826304e45c28031009218d45ca865b0152067c0d2826d17122e1c5c88107021209dc5c68251026210a433f8f4d173a3fe45d284330d762e8a098c139170a03c429981308cff09b45c88735006210a43238f4d04762e943ca86d725c109de16c82768cb704e45c280f1025918d609c8b8501e206ac096426d82722e1439a80f1006218d416882cd059e0b2c5d28b8d172a2e3c0d5806f04da37cc06d8b9d08662e8c3258c011b561dc47ad463582722e1439a80f1004600a402480cb019a03a45c4819f025a375c2e1cd47000247ea13bc029004601240658139170a00bc0d6819f034a2e845c48b871efa041c333824484a701bc09c8b850e6a03c401780490356094c5c88277171a0b342108dd708a341245d286690489108616682e9805e4bf213bc139170a06ac037873506660ba425184c7099202b45d08ba50f8a420a129c139170a06ac39a80f10062094c5c6833304ee128c26384c920662e842288ba484a7094c5c38109020e04e45c281ab005e199c21080c90946131c264824b20662e845d2833108a31f1c841442184a62e1c08381090cce10845cd806f006200bc21486350a6612c42288ba50662232a210c253170e04240838031005e13042108b8d0cce10a4299837708a304e45c281ab0e6a03c443d442189820ba609c8b8503561cd40788031066609de13687c3073509b66ee8e03026a3b5c600425382722e140d580f104da054c2be931701e204e45c281ab04da054c39a806f0afa09dc1298b8d0666170c5d081f700620ba421485331bfe42042288e0a85d3191c1748c01174a1e4421087c51eee2e2213bc4c709822e842bf8b9a84a701bc39a8139170a06ac0a28277015a351c8198823006200bc1298ba50c6a191c3308d5317462e6c36a86970d7918d609c8b8503561cd40788031005e10a429984ef9bfe0dde198824684a70b6c334825284ef04e4018802f094609dc4658669064a3e742144277974a12c498b426d82722e140d5806f0e6a1de43bd87451bba02b40e58b8d04da0b6c5d284ab173a10ac2198b971eea2e8a136c4a302722e140188023005200bc02480cb04a619a45d284ab2581094e1258429066214cc84041cb8efa1f1c3d087791c0607dc1998267046e0b9c75b41398e6a03c40188101170e01b40e582770272) (ReplayFast.packedGroup 6 0x380c11d8ba505ae2e3c1288e84847704c45cc87350ca2094411d42e985a62e340988b990e6a0b441658ba5171e19440378da718010b4e0a58ba102622e6409c8b850e6a012417480c905a60b6416682db171e2e545c88ba500de06ac06c87610fce136c2778b89072e14cc29d85e50c022e7a1cbc3970c8e04e45c282e9059a2e4406c873505a62e3c03782d9172a06ac6f98ded02624b8a277c2e9072e052c5d082d3171e0b6c5d2806f0e6a0b345c880d902722e1416c8b9503561d843f384db105e1dfc0648049077a1734972439782962e8417482d3171e0b6c5d2806f0e6a0b345c880d902722e1416c8b9503561d843f384db105e1dfc06480f1005e01241cb8b89077a13bc2e6c1ab0a6617942f381d489b700145c38131173215f42cb894517350e5e17482d3171e01bc39a82cd1722036409c8b8505b22e540d587610fce0b6c5d280c902962e840028b8702622e641cb85330a762e7c30084211a6e2e6c2be8944872f0ba41668b9101b204e45c282d9172a06ac1698b8f00de1cd4078802f09dd0ba61748131173204e45c280f1005e4294323841b0fb2351c121833105de40f2174c139170a14cc174814b1742058439a80f1005e0e5c3ad81ab172a00bc13644218986499a1cbc14b174200145c38031009201c40008b9b00c2130c2cb845d0e96179423387f91ce10ba60a58ba102c200145c38131173204e45c2873501e2008c014802f00922e7472c84bd1712067c26d85330a762e7c2ff85e50b2e2e6c038875a82c3008c0148049019a036c06584bd1739052e017814b171a058416c92fd02962e340b082d902722e140d68131173215040028b870e6a03c41748dff00de0e3e95f8b8e85d300bc174823d8c8e09120b0cb9502622e640788139170a058432787730fba37740a58b8d035a150439a823d1bfe4acc7f1423d800a2e1c08480d917220b3491b864705d105860a58b8d08422e4406c833102722e140d6813117321504017824725ca090a0a5d1d102c22e44168814b02a700145c38031005e01bc0388b8f02a62e6a0a5c16117220b443cf814a83971944128810a82c3036409c8b85035a04c45cc8541000a2e1c39a8031005e09440858651174a052c0378071171e2e6c16b8153898a09f40b08464829704e45c28735035a04c45cc854101e2376a085cf91240a1072002c14b000a2e940858b8d02722e140d2806d02622e6439a80f1004600a402482d10f3e054c06580ed173a129c45a8dd70efa2e820a9c005174a04e45c281a500da04c45cc873509461314265876117362e843ee81ca829700145d28139170a0694036813117321cd45c880d902a61d843ee814b098a132c5cd8ba103970f5c2a08414829704c45cc8139170a00145d28b910296042c5c68333172a1c8c5d0854101b2069439a806d02a61d8441280310b9a15f42bf931482a704e45c2810b171a052c1998b95000a2e940988b9909664b620a5cb9102a6042c5c68131173204e45c28023005201240a584a3094e032c7fc88671711052e5c8814b172a03640028ba502722e140d2806d02622e6439a80f125b637fa0a5c15301b2042c5c6802f0396196c0a5927f171d072e0988b9902722e1401180290092128c25380cb1ff243845c4415381b200145d2810b171a04e45c281a502622e6439a80f10062032416e82d7172a2e3c199836303964c9c32d400582162e3409c8b85034a04c45cc87350ca212d400281531722036411e8333071e2e520a9c005019204c45cc810b171a194409c8b85034a03c402482cb059e2e3c5ca81f725ba0d8c199876f0a6614ec497823d17422e7c3c680db0eee2e748838152800b04c45cc810b171a194409c8b8501e2008c0148049072e001406680db01b20ba40658b9d17220ccc25e84b9172a2e4c5d08b9b07823b64745400582622e6425a810b171a04e45c281a500da1cd43af8dab0f262e44128909d000a37423c9c139170a042c5c6823d17260ccc5ca8131173212d40d2873500da1d843ee875f10461d643bb83970ca203c4018804907820ee41ae86c102a61b442be83151dfe02dc5ce846507d3398c5cd423d82622e6425a8139170a069439a806d0ec21f743af8dab02162e34328823c872f04c45cc84b502162e343288139170a0694036873506620ba41bbc75f0ec236ac3ee823d9dfa08f2174c131173204e45c280f1004600a402480cd01b6032c5ce84bd09722e844cd8b9a821700bc08582e901b2443c5c842e982160ba4017839705a60b641668b8f172a2e441bb865a872f042c85242e982622e6409c8b85004600a40178049094612d425984a7174a2e845ce82db238e3a5c12583990195042e017810b05b209b69478242821704e4017810b174609b406d80d9173a2e4470682cd1c9e0c941a883c701ae2e22136c647172a042c5d1865f05d204c45cc8ba5096a04e45c281a500da1cd40788023005201243af87611bfe1f1c3ee85410a762e845cf83e904da2e4474b8b9d1cc62e6c21d88fe84db191c5ca810b1746197c5d282e902622e6425a865b171e09b40a5c131173204e45c2806d034a03c439a8dff0a762e7c2a08ba10ebe1f1c3ac877709360e5c0a58b89077605ac714465b82622e6409c8b8500da069407887351bfe14ec5cf854117421d7c3e387590eee3c341b18eb702d6126c1dd8e291711)) (q (ReplayFast.packedGroup 6 0x1dbe5c9847586620d141a08b8508ea2e523adc03d019a40440318b8904ae03a45c8475984a203643a280668e6b0cc409d467fa52e19fa327cb97007e133c2ae82512552411c5cd844704831d2c3fc87410ed2094415c80d9241210bc2998b9704824bec5c48ba10aa62e142778b952552193c76681328c9f02a40d28787170d13be5c281ab1cb9136e5c781a125650e6609e813b0a8a36b2141c28309b62e445d18b9309de0e645c682511712036421e8b9f00ce1d243d7843308722e645cb803f0e6a2e543918ba123ce068c2f59318873302d432f8249068a0e645c24283897e2e8c02482830c9d196e80b8b8685072e8c26d8b910cb60ae42778b8901b212fc02480670e921ebc21c8b97007e0a0c39a8b951112032c3ac8075033a2e1a3acc4bf0092032c94481351ba11cd63d4838b1eb90a0e16e82d7172a2e3c14187a882b306840ac465b897e012432d44ef897e012407584ef0cb70944327cb8d0ab30b6c32f906889df036437384bf09de193c5c787410ab22e3416d93008c9f018c01f85cd88722e5a2acc0051b9237a4742864706623ab45c283331f322e52277c0eb0dce12fc024807705ae492468f805d170a2e6421e8b9f0a76019c747894d173644ec323921d227d136e5d18f670cbe2e343238439172e00fc5c988fd1ed22e245ca80d720220b143a08cad1b9248545c5445186621bc41a68eff072f2f5c5ca4377800a012478042d3970a008406c8b9101b62e7402481eb10de2e6406b8b89019a0b4c79381ed1bfa2e842ac854111563452169c0d91722035c136d29b171107ae06c8b9101420b4416682cb174a2e345c7864b04aa37a40f58c0f173107ae06c8b91059a2e3412a82d1174a192c1658b8f1bd21e4441087c5059e2e541368005009204f409d85330aa60cc45d0908310fa1e3c1ae857d03d509b65c280d917220b345c682cf172a0ccc12a82d1174a192c1658b8f1bd237243a087911a8e0274096800300c908ee02480cd01b62e7401080d91722381c5d2886f01962e6425c8fcd07ae2e6a116c2cd04d907ae6cb8b8682c3068c810414b88662e8c010805d0092052a0acc3bd03a9054e02484331746008402e84af1736052e56a9026826303b47034129971204a40988b910dd61cb402e8b99095a2e6c05080ab00b62e3406080b109460ccc7998b8b06220a943908d2908f613e2094c135009204a41688e96826b01e40108b9b174612b489e413180b604c45c6412997122e4409484a30092032c0988b8d0e460e6409a41398f061d1480841358252391a098d0e10e5904a616d82dd171a43845ca4005806204c45cc8005170e04a425184b3095a0e5c5d04129800a2e1c09c8b850e6a03c401180290092052c5d08159025204d45d281530996032c0b08b9d1ff23a7c5c49101172105860988b99026a2e940a58ba103d604e45c2873502b204a40b081531cf206ac39641eb826a2e941698b8d02962e84011802903d62e248d78251172107ae094814b174205840ac8131173204e47b58b84826b052c5d0812902c205640028b8702622e6409c8b85004604d45c88e9f173a07ac7b58b8883d707ac094814b1742008c09a8b9102b204e45c282d3171a058439a81311732194485b8b950052403c1e280e9098643ac18a897d049e2e6c36887db1716208c14b92810d7907ae094814b174204c45cc82d3171a058439a872a826b04c45cc82d3171a19440a58ba1025205840ac8139170a1cd4011802904a2042c0cf8b891cb24a145ce412982b20b4c5c68131173204e45c2873503d604a41168ba50ca242dc5ca82cf05aa2e445c7825125be37a45ce87950fba40a493d8b9b1a4a2e5a094c0c902b20b4c5c6814b174204c45cc8139170a03c404e80db01b22e745c8845105a20b2c09a8ba5171e1dc43288128845b05641698b8d02722e1439a80f105ba0b5c5ca8b8f03560ccc74841eb82b20b4c5c6814b174200145c38139170a1cd40788597173601c40f5822d174a0b745ca81ab1cd508b60f58005170e052c5d08597173615f40ac82d3171a04c45cc8139170a1cd432890b7205e2e5434b82d5171d07ae064815902962e8409c8b8501e2027406d80d9173a2e4422882d1059604d45d28b8f0ed61f8426d415985a62e340a58ba102622e6409c8b85009214cc29d8b9f02b2036c06c8161173a2e4406485ff08a20b4416585e5174a2e3c3288c011dee136a0acc131173204e45c2853b173e14cc1698b8d02962e840028b87004600a4116819f03562e245ca86010e462e940ac8e59173a4a145c8900f078a424a0acc601016a032469b83a702b207aa116c2d3171a04c45cc823b172a08b416782d505ba2e445c78ba500de07dc3288251215508b627782d3171a0ddc5c9833104762e540a58ba1000a2e1c39a80491be61d843ac87450f9237c42e6864f045a09445c8872307822e947e283b9171e0d7470b86c104fe4aea327c2d3171a00145c38735005e437471c8b8f03e60dac6b28fc51716402413f83bb1b462e422e6c23300cd0dde11d8b9502962e841bb92a6847704e45c282d3171a1cd4078833304760ddc5d281531bad0dde1698b8d02622e6439a865106ee13be0a58ba1000a2e1c018807117360ba626182e88477052c5d08005170e00c4064823b00e20e5e5cd82e98b2e119211dc2e917220b4c5c687351be6) (q (ReplayFast.packedGroup 6 0x2e2c03781f5049e2e345c98d3307822e240cc8b9501ae068432082c10ebe452c70687a1047e099c29f42d384d22e8434b90f684db030402b8b99174609b45ce82d31e3213145cd8e630fba1d2c94c803d1e2e2e2a169c4a31732015c1368b9d01b61cc44498ba5213a2e341698b9b09862e8459a9091171d0b4e2518b9900ae09b45ce80db11261cc45d2909d171a03045d18449099a431c800426d8182015c25180c9018602f45d1804905061bc474b84b9174a0c445d08b9b04fe0b4c5c6826d17161a045c7869710b10b4e1eb82d3083a1f543ec8df11a8e1f141cb83310f260d340998b84872f38349078fba869b1e4c228834d05922e52169c00500920b4a136c3d723ed08ee3d68b9480af08ec5c680c11746015c17d8ba50ca22e6411d8b8d01822e8c02b82fb174a0b1c2198435085e2e745cb839704d90bee3748b0a84db012402e8e7f171e00fc5ce80db173e08ec5c684ab04da01e406582cf1e0a0182136cb9d0092307c2f385ef05f5015e11d8b8d01822e8c02480570dd21bc41818ba5173a0b1c3288b9900ba10d42178b9f172e00fc1cb8e7f01962e3c1368079183e0f142f78b88872f131c2608ba1173601c420f405784762e340608ba300ae3c641888ba5056a0b3c1658651173210bc5cb803f04db03045d18433173a036c2558f0504a74044136405784762e3432380c11746012417f8253173a036c1cb8b9900ba10bc5cb803f00ae2e3c03782bf03ee107c5d084c7019601d40168079170e10a45cd8553094a0f546e08b84883f10bc5cb91171c75015e0608ba3085e01740028049052e39fc02b841f08461afc6a143979b424a8c394425397460a0c5d28651227908ee32380c117460b348a5823b173a393c21e8d888477191c0608ba3207e2e3c024823b174a0b0c166906904a62e6425180db166a2e846d084c30dda2e6c1eb8697072e2f9c8754397a0722e2c01e82cd048a07c48a5903f1f7a0c1c1cb92b1170a370491b869f170d0e5e5598aa90d222b3211dc2cd20d202f48a5805b1b49030600280490042030432387c304762e343c790390fca2e2c01e8253173219245d28063098a132c3a08b9b17421f4c4a682d39726150495592c684a70b342a682528477030401080490c9619345d28b9903d70b444f340c183d6016c5c6825511e22e4c0f5823b00ba016c33a867101821c8c1e09067062908ee02d8b8d04aa01641698b95058a13ba0f5c021000a01240f5825504b61f0c5c68b8b172639dc43281f9068a128c19e82d31fa22e5c2128cbd173107ae3e38ba50042012411d81eb171908ee11d87c7174a008433a8005009239dc251842517321cec41a8b9d097212f49488b9b17420e5c4328b8b0cb204ec169439787ae3f343ec87c500e20b3402483310f261cdc06b82d317120d341cb9114906b008400280db0cb22e2c0fc8fd1172e0ddc01f87e78fba1d2c94c423b8042012411d8b8d0f1e0b3481c8b8b0fca19645cc886f0a9a2e723f2c00501ae0b4c74d8b888cb300f4251800500923e0c0318b9b0e82130c3e98ba108364c4c95692c684771f1c5d28021009207ae11d8e7f01962e3c0f584838cb237a211dc2c70042012406484a3047642a45cc886f098e13045ce8ba117361b4c24192cb035206bc0fb8b87172a2e3c1b5900903e62e2a11dc00500920b4c11d87db1b563bec09d47c78042012409882d1173a032c06d84a3099213142658b9917362e8473180710fb637b46d586cb0f863e0c01e8b8b20722e3480e8de9172a2e3c804836b06ce44a23e1c25504b62e3481c8b8a8f5b0f145c447a9a5862e12140c28105ed1e9e15e8df28e6b4bc45cd453d894e067c29d853d001a2f1234cc005253914fe0b18b868a7b067c29d81be86ef129c765427797322e3415c80db094600140249285174a13142658b9b174201c41eb83770ebe20bc6f98dab0e8237b420a92c7066209da1bbc005009206b45c28377129a1f6c3ee8dab0e961cd413b4361974a13145cd84cb17420f5c03881f101b6128c0028049045607e41008b8b171e0adc140879f10f21d7c6f988350db21e846f68fcf082a105c34c92c70a7e14f42a08e89170a0d845da479f8f263d9212ccb910db2036426484c1174a2e6c12281f904022e2c5c782591bf51e4e0d681af1b6515361af8ba10952036c81c8b8b007a153426484c1174a2e6c1018ba304b61b4c03190470e962e5c3fc84d90bd24b3a101c2031fe115363b8804920d10d7e02484c706be0b343b8906886bf131c5c88793085214cc2a9854d170a0d7c3a08769048e091419882d9026606ac5ca479381b600cc1e883db07c62e5c5cd84a5207e33dc5c78ba50dae30923c7c0490ee239da320cb930f1e2e4416682c100de4b4c06b833100b601241a28475170a2e743c98ddf0c823f6c03a8e9f10de454a3c9c0ed0092128c09a8e768f1f0b04130806f25a6035c198804905be1e3412e825717262e8c5c592d703f21e3c030805b000a00dc01f8b9720da10bc5cd84ad17311e3e1de87410f1e1f041ae8f768f1f001402487410e8e1f043c28eb724e64adc5c3478da5a60cc45c880d9000a01249478b95077a1e3c3c68b93068a0cf45c292af1c4640ea3c7cb95171e01d45c3904306c623923c6c33101b200141ae83211eee1f0c3a292ae8ee31dc48a5477d9e3a2e823b8c0ed173a) (ReplayFast.packedGroup 6 0x12ec065802108662e8a0a4c0bd173a016c0248149174212f44a780cb171e0084141823e829312b403880bd173a016c02b80d902920a0c5d282bd0f3e1cdc6e88647007a40c45c54149895a015c0248021019612fc5d28649057a390c061c253172502f602d805705be012405e8ba30042097406580c304b22e645e18ba506c2132c262824b17422e6c1988793255a1504724894d00061f9a061cba3018610945cc40c38c8e128c02b86d904ba03640248bc3174a132c2628ba11736398c3ed8ded0f5e1fcc94b89590bce2e240f683bb24b60bf45c7827f1ac502f602b80bd1732129c06186470cbe2e9415e86d70292080c12b8b8b1fea1b02101c0d9253200dc003803f007a21745cb8b8b0fb618e40fc87af044609fc17b41498dae129c06c87410e961f4c3fc82f8818702f45cc805705be01248188b8b007a095c94c87490f5e1e74122836120d1030615b8280817b19841018661009213248344057972203045d180bd02922e7402b8b8d059a19842a6405782922e745c880bd00ba012411d8057095612945d28b9b05a201e4065405784d208ec0618b8f057e01bc5c98149173a036c5c880bd00ba015c0608ba3009237cc7018c01066209b45d282d105f6032c13183c1233509b65c8805701862e3c15f8149173a036c134806f1be6380c6008331047602f402e8005009209b45cd807901960b3c165cb9506664b22136cb9100ae030c5c782bf02922e7406d826900de1d843e486c284d308ec0618b8f03ee0afc5c98b91017a017402b80c1174601240548e8d059e0f0406582fb062a0c3403c8ba50da209fc5cd82678d2e09a211dc0c3171e07dc15f8b9302922e7406d8b91017a015c06484a3098e13042648ba117362e9411d8253a60606b45c2423b8d2e01bc3b0875f0f921e8435e8ef50da209fc18840c384762e4c1278b8b02922e7406d8b91017a01740248e7f038a030c26384c109921b441e383c117422e6c5d28b89172a01c416381a11a5d08ee0a48b9d01b62e4405e805d00ae01245c982531cfe08ec25184c7098213245c58ba117362e940f98071213e0b1c6d5826d1c71094e5c98149173a036c5c880bd00ba015c0608ba300922e3c03782bf1bd2380c6d5826704a6032c25184c70ebe2e84136d30320fe2e12129cb8f00f223cc1298b9a84cf2e3c03780db05a20b3c5d28b9509563a3487442538cba08fe5d2869711e908ee0a48b9d172202f402e80c11746012473f81c5121a13043688b97173600fc8234149972203045d18433017b015c0608ba3173202f41418ba5029210e45cb83d308722e5c01f84b5082e1f743a58252829303045d180bd0de205249068b8c82932e640608ba3017a1bc421c8b9707a60a0c5d284b500ae105c0a48ded19da08ec18a8b9517120b2c06b84da8477030405e8ba30de20124127830f20ae2e2a0a4c4b51bd647dc0fb8b8b0d022e3a05ec0bd1732015c0608ba300922e7406d84a7047e2e6c7318ded0fe605245c780771cfe39dc5c6823b05a61b4437484d7174a400c1638397121a093c5c5423b80b22e1411d898b058a0fa211dc19f035608ea0a4cb9900ae2e7411f8b9b1cc61f6c6d584a704ce05245c682bf180209b44c583310d422e120a4c26704c22e6402b8b9d047e2e6c73187d50fc202f40608ba30092016c166904f0ab239dc7de8ba500ea0b0c34b8945170e262c0a4895e84cf08fc5cd8b99173a02f40608ba30092099c5c682cd1d4241a2133c26100ae398c3ea8df1094e03045d181f7057e262c17d8b93174a3a3477a82cf1c6908fe5cc8b9d094e036c05e805701822e8c002804900f239dc5c6823f04ce0b4c5c782bf062a0bec5c982cf174a2e5474692b31bda380c20d892f0a660d36198833325410b4e02490251cfd099e05e804900f239dc5c68b99094e036c02b8267174a0b44065802500b22e141368b8f04fa0e8c5fa8b9484db129c06d8261057e2e4c1e08b951d1a0ccc9598e031801099e25380db00ae0b1c1cb824f17162e4c1e383c117122e540d081c5171e3c149598ded1ba9071616581c4847f02f402480791cee2e345ce8b9901822e8c3748ba5058e0e5c1278b8b047e0c1c76d8d6c847f03045d186e9174a2e743768721058e0e5c1278b8b01862e3c59a8ba1094e036c02b8481197a2e5a061c2cb19d502f65cc805701822e8c064823f0e3e099c05e82fb1c9e0c545d28b9d0da2030c64d8b8c818709fc25182c7072e093c5c58297171e2cd40fb82d2817b099c2518057018209b45c6929b1712035c05e8b9d01862e9426584c5069a2e845cd8ded00e240741f4d2a31729030e25182c7072e093c5c58b93052e0f045c78e8d166a262c39a40bda5362e2406b84a30192030c05e800500920a0c74b84b91d062e945d08b9b034601c46f98ded205221dc2998542872f036c395434d850613141f48b9c84db099c183871f0182015c25180c917462f9c32f8ba504da2e7465180d7197a1732136d00117422cd45c7876f241d099e060805701922e8c78c8311174a1bc45ce80db0da243ac251826d171a099c5c58b93078e0f045c48b9508ea0684907930f171d09b625182c717260f1c1e08b89172a06844c58b9b09862e844ac87f710461b02133ce51207108fe0608b9901922e8c13690ed0182128c0648ba3000a012413f87210dda2eb414d82a5171e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c0748b8901da2e7434c81511732152c5cf85ef0aa644b45d081350a66033432392ef1736058411882351569054609a87d300ae004c0748b8901da2e7434c8533019a0014253897d129a106c5d28b9b0c8e19345d1924f171e0afc3eb81a30ef9052609a87d300ae004c34c8533016a1dc443286471716421c706855103e22e643d1841a826b015c0098135171a1d0406680b1015e00143ad8e4117162e5c43281f906963f4209ac74100ae004c0768b9d0d3214cc06680bd04aa093c5d18b8b172639045cb890d171e10bc15f8b99094e1f5c0a88e8c8217015c00980e9171203b45ce8699019a02dc00280490a9615142a48399173235045d084a71faa17b426a8b9708ce41c48a040139722030c5c6825100261d0405ec057019a019a009c69900262e642a98ba10a962e7c5c880c3171a094402b80cd0eb21fcc05e8b9d095217a426a84d90cfe4a5c80186d7172e2e8c5cd8ba50446197412040bd90361a640098b990aa62e842a58b9f0a66015c05a80eb1712068c2f581530b95004e5c880c3171a0ae412886990a6602f43a087d31b92042c101823900261062085c6990a6602f43a087d31722030c5c682b900ae09446e48005173a03bc2538415002608dc1988eac817b0014024813b1722030c5c682510d3214cc02b80cd016202bc0028331017a2e842a7875b00c62e2c01f81f71a823f445cb40bd8572094402b84b3017a068c5c48ff9253218d40038f410f2902f602b80cd0216080c05e8b9c8187001402487e9027502f673c80012531015e0a48b99026a08fc02b84c701862e8202bc1491732015c05e8b8d04a208fc12c8b8503562e5402481a5170e01d402e81ad174234ec5d281cb173a1b5c7f28b8f04960ae406c82530e821d246e487af1bd20bdc94a864704fe2e2c6cc842884b3092c34c425380ae02f45c6825101b2019a125c1491732109c1258b95047e072c5ce813502922e6402e8057017a2e3412880d90092094c5c281a5035a2e1c5d080750a8e34ec5cf8ba50d76019c5d1842f0c9d094e29981cb173a04d40a48b99017a2e3402b80d90a96154c5cf8ba10bd24bbc3ac8b9b0fe6135433f9002849708fc0a48b99035606bc3d4423f83962e7409a81491732017402b80bd171a0ae412880d9000a01241258b8f047e2e5c01f82231ba21d04038800b1b922e6c11b84c106623f94165423f84962e3c03b813502922e6402e8057017a2e3415c825101b2012411f8df300e22e6c26080cb05ae2e9412986470cc5094e0a48b99017a2e3421783650c962e8a125c13500ae02f45c682b901b201bc6f9823f80ae02f43ac8b8c844700fc94c41cb826a05245cc805d00ae02f45c682b901b2012425d82230506008406582d7171e01bc11f8df30e8a072a11fc22302922e6402e84bb00920a0c01080cb05ba2e540d781a7174239bc5c3423b833e2e22111cba502922e6409a8057017a2e3415c84330eb22e8c42b86d50c961b020fbc005009204ec19f8b92826b05245cc805d00ae02f45c682b904a2036402484a303ee13bc5ca8fe5171e088c5ce8135174a10ac5cb803f00be10cc3a08ba31b92192c6f4422384462e8402b80bd171a0ae406c825103ee13bc5ca81491732017425584a5174a2e6c03c8d3a826b088c5d08057017a2e3415c80d904a207dc2778b9502922e6402e81351a75088e02b80bd171a0ae406c825103ee13bc5ca81491732017402484a9096e12bc5ce8ba517360b746f141f782922e6402e8057017a2e341288005009204ec09e83310aa62e8425484b7095e2e745d28b9b0506378c16b8b8f1d0a37243a081cb9eea4c120a4c0050092052405481ca829305245ce805701b202f45c682b904a2080c85441cb83ee3c040e542038ca2088a0e5c1f700b2072c25682031735072e0a48b9d00ae02f45c682b904a2036408581cb044719341418ba4840705245ce80491bc605245ce8057017a2e3415c825101b21cac5d2828305ae19345c78de90f2a37243ee87410832001c48d41f782922e7402b80bd171a0ae412880d9170a2e4c0fb864704062e9414180212152390c2598b9b174204a4301822304762e5444b8d3a8477094419992470f2237246a3874105de000c48d422382922e7430185330a7634e42108b9f0b1a065c752420380ae02f45c682b904a2036439541f780ae02f45c682b904a203640fb8ba50ca212d41b2875683ef2e140a48b9d00ae02f45c682b904a2036416f8049050619d432683650a3a390c71f8b9b174204a40fb8483171d07de924913b004e25848e241498826015c05e8b8d0572094406c8049250a09dc2538ba502922e3c03b82d7019601645c281f710fe39120fbc1ab04062e520a4c0bd171a015c1289285174a104c13b8149172a0b740fb8203170a3ca403a8b8703524b62101c1ad25b107de05e8b8d00de129c02b82b904a203647224149817a2e340fb806f094e015c15c825101b2001402481491be639e47018533069a08da0a4c4a700ae02f45c682b904a2001402481ab170a052411b87951b921d0448d8007027a14cc7a0414983562e1402b80bd171a0ae419886a0817b02f416d82d90e4d02f602d805701b2012405e8b9d1bc62e6c03882031732052425683d704ba095c1418b8b17262e948188dcf11d20d1415e8647172a2e140d58dee840702f45ce805b0092) (ReplayFast.packedGroup 6 0x3340018007017a3fe425484ab02162e845d28b8d09de1cb2003c007172209440048b8c817b000c003805701de02f45cd80c1173202d40a540bd80262e1425884af017900260038b91000600241ec4007800e000c0608b990152004c5c28057019a02dc05a804901da03a48248b9d17122e9425484a502162e845cd8b8d07c61c8c5ca8ca7066609545d1865d085210d45cf8f250bde2832003c00301822e640548013170a015c06680b70662001c5c68129095612945d28b9b07c636dc12a8ba30cba10bc2148b970a664b44720412980262e1402b8b9d1ff203b45c488671721001e19880c1173202a40098b8500ae03340038b8b02162e747fc80ed17122e4412b812d1bca1e347ed87af040210cc5d181291bce2e92094c05702162e740768b911ff22e2436a8957257e2e52085c0c1173212a42558ba1174a19a41af400780ae02d40608b99212a2e8c00481f9048a001c5c88669174a12ac36a8b9d09ea274a060c013170a015c25384b509662e747fc80bd974a04a45d0400983f2015c05a8245000e2e4412e8ba3212a197c57a8b98800f015c05a804901da41245ce8ba5094e19a45cc40038012001c5c6800301474a3c0098b8500ae033405a82430492366c5c5825704b62e445d180ed01d219845ce8b89173204ac7b5400380262e14001823b000602f43a487af0e821f4c0098b85035a2e840d28b870012001c5c680a3026a2e4402b8ff902160d1c0a48b9902a22e2c1c78057019a4aa4060415180ae3fe405a80b1015e00140fc8151172e08f41bb414980ae3fe40098b85035a2e840d28b8706be3df4333410b80ae000c05e87410f32004c5c281a5170e00240038b8d014604d45c880cd016a00140248149171e042c95e4149a02e07747e2410b83ea3a62001c009000e2e340518013170a015c0668dd1000600f46eb8b8b0662072a051c06f00da2e3c95f8b86800f00240098b8500ae033405a80050092001c0858b8b03e6080c3a087470f3237243c2823706622e4c0a48b911d322e3c05183bb07862e240cf92731ba605ac036865a814701240858b8b03e6015c06680b50012001c10187411b9208dc198879902922e4474c8b8f0472004c5c280a31f8a43340d28b868217001c0048013170a015c06681491722042c1dd82030e8e1d240fb87850f5e2e2417a819f071649ca101c007017907de1e18b92821705245c880070012004c5c280570146042c0d6819f17422e247fc80bd0e961fe40fb8b99250a4a9a0fbc05700262e140cf8b891ff206b45d081a5170e001c00480b1015e00147be81f7172e4aa43c341f780aa0f6c6c3410b800e042c02b40a380262e1402b80cd00de01b40518b8f170e43f46db4149800e00240098b8500ae03340748b89033e36dc5c98331078204d4037806d251504d60098b8500ae03a45c4819f0217033472240078012004c5c28057019a094412a824f17222e8c5c58b9301da03a41e08b9d1712067c085882f1be61d046f68e41026a2e5c00380031bae08cc42e842f1731042e0098b8500ae03a45c4819f00de01b4946810a826b015c06680608013004c5c28057019a2e540d58149172200245c68333194e09547998ba3026a2e2a004c149172200245ca815390ca2e2c01e805700262e140768b9d035603349078b8f25661d148c5414980ae03340098b85172a06ac0a48df31c0620bc3a08153171a0ccc31a41538012054c01e8b8b039707e402b80b50485054e0048013170a2e540d58057019a05244178741016a23a40e58b8a829300245ca8013170a015c05a806f0002002c5c78149171607ec0fb81530e82372410188e91719080e199823683ef015c05a825104862e320a4c00900262e145ca825702922e3419988e282934c1c004cb95029200245c641f18c0210820e5c25702a7015c0668062825b04b46da92228013054c00480010662004c5c281ab00ae033481d806082a70cc40098b850356015c06680b5105e37cc3a0877f1bda37740e5876f02a62e445cb82231eea095c5d18b8b212a40c45cc864706ed072e0098b850356015c066800500922e747fc80ed17122e446e583bd09362e1c95c927282a7004c5c281ab00ae033405880af000a1dbc5c88b93067a05445c5803d04ae37420a8c1f91fa105261988013170a2e540d58057019a329c799825504a22e2c5d18b91026b042c4178dd70e82000c030410b80ae004c5c280cd00de00245c7812d121a351c5cb80c38e8e3902009c0c3171a05240e5813500ae004c0748b89019a054c1278b8b17260d0c5ca81a1058a20bc0378b8f2012042c1dd81508397015c00980ed173a1a6425384a925862e62085c0c3171a054c5c9824f171609545d18057002603a45c480ed173a033405a8049121a0a5c5cb830f1c821b44374874b174a1fe4824810b193a2e7a0a9c0c3171a052419881350f82015c00980e91712054c1ae8985172a0684162839a82a7030c5c681351b9205241988e85171e206c02b801301d22e240768b9d0d3214cc0669009171607cc79991210f46029c1638b95174a1c8c79b8ba082a3030c5c68149066204d43e08057002603a45c4835d073a2e540d091f8829305440a48b8c82a3015c00980e917121a640a88b990aa62e840d180ed173a12a42a58b9f0bde44b409a80cd02a6109c5658b5b06ca08bc417415380ae)) (q (ReplayFast.packedGroup 6 0x20ae35989fe90471aac4894809813a0182403cdb508b9009e02e8027002e111422184e51a5618ec20847f783460742292c52516911fa638c87e78ae615ec0e647e58b5a18223edc6950e2d1f5635986da8f93174c7fe47c783ba2cea3e2ca8707122b923e1c70b06da48b232dc3a3233622e216ac2d50cb51f0615c91430e511eb608491a68f530bec42f86dc8f4f16d429847a3968a148424146238c4607e431f47a1876e178a140c28123521c9a3cfc46b0f491e563ca8bba8f3b01d47154795976e05dc0b68ba8837f0dec576400d978a00340df479380d601c45d845938b26130c826472d8bda1cb2360c4ab057a1b5c3604791894a11ac26a8e1301011e3e2ba85ad0a611e362808b728f0f05ac483477d8e161446288850f00691dc625586d709b11dbe07483c506251d9e30881b70c111d9630c86b30a450d0e394860b06861822321d13517fa190a3afc70d18fd1d6e02682248eb33d2c0974757898a117a39dc0e125cd1cde03b882a8e6b01b473647318a721172396c4a501be0584726472b83760da44a946ed87460dba36ac90906ad1b0e1c4838715011afe2e887248d7b26dc0888a008d771c9c8d787288d4301bc15b8df28ce318b4740894c87fb1aac348867104360ff234fc4c521191a660de81668d2f134c36f46818d1613ba33fc073055519c6338863c8ce700c400f81248ce313ac10e86448cc7198c3c145579a5a41342ab466980da15fc2578adc8ccf037417a923903a9198e6ee845c8cc3291408889f6858b140c7d742c1858a0b04658465b8e1239d20a1c103028519668cd8d7089030674240434381d60d0a328c19d18a104e601f81388a7b037c29e464f80de4962320c0d924791476017851c864f18a4193408d8c520232277c4ef1b2918d6128901e8c5b12b446145d988d24baa2e6c4a71e05172e13f8b22801303b4004458d819e487a2acc0392489154629b8c048a9b05b44a445458d4e418a11ac17f046905a60dc81688a87039c8c6453f876246d2297c3251d71147600d8f9489df342458444db8bbe3b921f2c3db07ca14ba266c0e31f15126e07191088293165c0a4448380a2361a240c0d124e911d608e812100a63eaa22ec1a52461015e151805688a316bc3084447850a48ca213c03d04b64a62211c1bb1fc910862e4881b0efd0b6616c8248883f185459b86771ef6072a20ec5ab23e90fde3538f4687d3348c0c143d98e1224b42ca8d58879f1c3c8f943c98d1e43421cdc30b0d461a4468e43998bba3ce21cbcf4f21663e0416d88e8871f111c76e844486eb2bec39343638aee04f407c810522610d862d88fb712e10d7e2d88d74869b16c48eb434b8b5a25e21a3c61514a50d0e25f805e867f07cc38983ce867b1a148684333880a263a187c32b1e850c362ab80f915fd0bf612482d906dd0bee33d8b0c85f332c41b18cc282f3204441381790be509a6134872885ef0e044ea42ef863e21b2169c8631082294a166c4a709ad0b2e02283f30fa201fa163c549224d0afe0cf81d08573152490d42838e0e0c9419183fd21b10a068d485e312b509de32f91b884db1014926426987960f248d7872682af130c0ab4259816a4462129c9b3149604444fe40a18ac2201c40487d30f06105405480a103a1092e3ea8743082a0284030424184b618ac03290b107ed08fe25c845c827304e4463423d9dd636c4770423b81ea1d9211cc0c701661bc427c423781f6059211ac0fb03620592118c04b012508be262908e845b1a9c7d0420383863652100c4d30db507de1d18b0483e71a9c18386fa83970fc4316415787ba11920a9c031003e04720a8c4b908fe11820a5c079098640320a4c1bd15ed04d68688d89224a0d441e486731ad2449a096c6770c2a3c82095c403247d04a63b381168217055c1ba829d0321030607b8e30817b3afc0c840a3895206bc417405f85ba404a02bc0e5009a02546908df6809312148b8403781f6314a009c0dd0f4d002616886eb0625001e06f8f2a800b013c8364003800a0cc405e8b8d00262e140018057000e21945c592f725e5001e0028331017a2e3400480030156015c0668b9101de0af415b8007174a2e3c5cc82831a1e4a943238b9b197a4a0a002c0bd171a004c5c280090006015c0668005009200dc5c880ef057a0adc15d8ba5171e2e541418201247a03049868740806f02f45c6800300262e1402b805f172a00dc5c792f7171607e4116403780be2e5405e8b8d0146004c5c2800900ae03340028049040203045c38e65006e00f45c58297043d017e02b80ed173a02f45c680a300262e1400180ab014e03341649113174a017c3a08caf18f103061b590171aca365c2d59276817b2e4c0098b850012015c06680bd171600f400182c5172a0ae45c883c1057e2e3c051800500920d6c1988e65170e0dac80b90a11b2d02f600182b917220afc5c78057016a2272051c00301462e3415c82c7058a0afc12a824f17222e945ca8b8f17462e2c5c983c10dd20a5c18740a3800602ac02b80af0092028c5ca82bb25ea2e445ce876f02a5028e00180ab01450026001805701d22e4415d8b95056e2e3c15e8ba505722e340558013170a001c5cc80090e824b6c962400980ae03a45c8800305762e5415c8b8d0bb24af2003c00305762e5415b8b8f057a2e9415c8b8d251e345a001c01300ae) (q (ReplayFast.packedGroup 6 0x33020e9c1a303a50a0e348828291cb466c472478d8f1a2dc2568c37d137d2aae1d183748f5b1c7c3858b450f5906fe0df8ad706fa2c9a0dfc387037d2a260c18af315c129fe5558b6306f62cf218bc2a3062d29ee5688a7f06fa2a22444c4bd232914c60b7887284cf12c4133440988120144298415d8062006c472888904e205740654a7994f20de453d4aef89c61b1c37c4aa189ea2a82575cbff17562ee462c45e38766178a4a5c4ff12952b9e813921d08852b7e0c185ca959f2b7c1be837b159d2b7e573838716392b4e5778b2d06fa2b7a2e5caeb0b96455c5694ad187160dfc5684425884a1792585c3a715ea1be2497c307125d2a4658582ac950b2a145484ae581c60aba487c1bd121d2b86572837d16612a4e1af8e691edd1f163e28ae107162a4a414c0210cea20a2577c37b070e2bba5b2c0f912112d6e97c8f2f0e490666026805103312d261ba872705b60d5a597c3b509d92bc62ed8f6295c30e1c3e24a9195c20df41c58b2f03062a42542c38706f60e24578818315092bce1c3837b0f8a060c57940ff81fe2d2259dc0b5019213e259acaf50df52c8e1bd8b68963f091467b916c96334be43794b159c6e0134586d20909312c2e87382ae961335ac5a24953876e254a581c01f25f12aae1bc8381165904661fd811892b7256c5c04aa186161bea54fca9f06f60e1c5504a9f95560df454f4b01954e2ac257fc3b7076a2bd257bc5050e152bd627184f501952b761da80ca87570eac56e4aed96ca27fa56ec3ad01952b5643386f28eb70ab43ad82ae959b494c2954acb8e3e1842564c1c301952ad683084cb21112ace26582d1019507362d281cc9553175c42646cd86421b341b84a87864245cc1d786cda24e0d5a2b4c4cb063114be36686cb01950d4e2978352858b15a41624a81811e16dc0ca436183c2233c1b0834c94a70e8c49689111a6e06f43df918893cf0c840de83708ebf19e43af499b8a0205d24ccc3f7030521961d1919b0686175c1d1853f0196078c30883cd0a7e2192424c83110922c7a4c5c71f056526162d68505176647f42e88f569303492c23a497da4860aba4bcc1b3028125de0b9887292e316d42988199009e3f0a12dc7370e4d07760ee81d71a6e1cdc12d42a787460a9c1508d8503020dca4afc1dd03ae0f0c58291dd019514262da8bb30a56142402d43c5878a1aea4adc95b12be11ac2348bd892bf33fc2378bda92b72f74683846d1a01255647d88dc92a7175c394405b80b6065a4a7c5d50bae0e9c449494986420ebc3cd8b191a950d0e1a18724928b024424c42818bc20a02497c3a323360f348bd81d71237230439349118746461c496490f8bea059419491848f470d342ad85d710c9156e2d8855a802f005c3d14737802e1cda3cec0170f391df600b877c8a23005c288465b802e196a1a1c0170685120e00b84828d77005c35d43fd802e0ff245cc0171171108e00b842286c3005c1b04269802e09a2141c0170505052e00b814a921b005c6b74281802e0a0247fc0171bc5001600b800491fb005c7e848f5802e3782098c0170261017e00b805e8633005c18c44eb802e13aa479c01724811a0e00b868291e3005c92b44f7802e13da477c0171dc523b600b924891cb005c8db48e3802e479246ec0172351232e00b91c69187005c64448c1802e256a45dc017235d22d600b8e149157005c8ad489d802e41b208cc0170231225e00b8cf89127005c58a488f802e4642444c017233d220e00b905890ff005c73f487d802e403a43dc0171fc921e600b89768603005c1804877802e3e3a437c017122121b600b8e5890d3005c69d4867802e3c1a432c0171d2d216600b8d6c909f005c69e40cb802e032a426c0171a2900d600b80349097005c68848298d4e13ba3f4c83f14a51f9e425883e8ae30ebc79243ff802e174c2b883fe8f93056c8b9455b802e2c0a193cd35064d04ee2ed813a8a171854386884c8277142c39483a920c22c4c6b3813b204e156a37ecf530b3d160e37e81ca851b0fc45d38179904e21844324175842a19e485c41718b7a05d46c088290ff605c4146417582ea05e42c1478b9b8e0aba2c0c44f127d0a4e22783f109fe0a4c33a87150aba386440087fb109e203c58091d30b010a4e1f8844f0526474c49f449f805e127a1ffc3431cbd096e0ad8372839b005c2e8893706861afa05fc869040102c62e8860a80bb005c46e88d704e6144202dd15f0331016600b8073185200d468883ff1b21009e1b58166804b03e409e4023a5aa04f200bc023002e15c43e440178046005c865805b00b21fa41ac888f115622245198d03004a009c29d8c3d042a096c45d86931895009e86587e906b2008c5198d0311121f9c00b805b2192325412d869319c9009600b805d00b6324c10a825b11761a4c66e40238f1616ec8f681cc802f005c0128225004647340e64023804a005c1128955118221642d68025002e089410f8823181a42bc011805d00b61f9c3498c2d1836193461a40238aba008c3c585bb1ffa0732011d0cb0aba362405f80b100b6008c00b8025043e089442c8955104616b42d79255023a303404980031106219c681802717dd219e00b8025217521964a091d30401217e6a38c7290b3005c012821f002e00948674857982e093c60548479882093c6214845894e105241ac6ab1e8d) (ReplayFast.packedGroup 6 0x1c94788872698031fbc3bf80d90bde07541788c9c97ff06d40f6424f982a093c60e45118416144212dc87b04b50c966fa8b2f064a2ad48308ec90eba0d5c0e081fb0f7e21dc2a24bfd81ae36fa5fbcce104a233f2423c84716e12fd6304871f17ea1ba438a4bf58d2a3b1a5f7c57b06852c2e1e08b0a97cf283450284d314292f962cb90c2959312f45644bdfa3c615ec4cb84e5071d2f764fd89fd0cee28025edc55f13f10f2e28083ca97b3007491a4bb380de3c5205ed17701792e1e36984d68d5313ac35441998332087a139c273030526160fb86ab055e1bfe79f8329885a0ca2157c3a30d561c9c4968375182202d416b83cd055e0f8469343ff8b620ffa134c35904d1141637f858888eb17442828bb3130a2e1c46b847497af2cf40304bd58e16350408388f49797335412e825519712f16813898f0d2218848458440963301c42568df2942f0e0c50b49439632110213dc2210d46244c0c1827a8d2f19f434b905b12852f0e2ba812a8cab19e430a86548a9f153c6a042a99cfa0aa46944bc188de34c41bb4b17816a02cc1dc4b15894a11a4712436986d23f6251ac7690fa615042598bc121e9276e01f80611c42035c641447d893e350223dc47b08f90b9e51a82e713b5211e4238cbb04ae09447b641b5836a06dc39442e785e20b9c4f44a3585d60b9c51a4b019e862d6a423ccbb0a76211a478c6eb11e1212e4dc89bf137a270c4e48c4f13a11e563ca89a28a5b212c2964af9859e1c9a575c2d923721c9a1a8c3a506a12b968f7852a95b7331c2598cce85db274c4dc82ed1381264e4c98724954f412c67b872694f71a4c868478d95ca2a42291c4c90f190f2e2de85228667139c7af840515f20ccc7c68b1509d50d461a883ca848b091424f923684272c04553821315b5233e4ce838913750d4653d88ce8647270c1f889c4842f085c4dc821513a900be017832306a1253e8cc8dc2873b008c6b5813c826b0c841ce813521e1236e46d8462919f2d048d843538e0a1c241a9481990ee0aba294c20b0a51085e10b8b168f4702dc2748aea8cff01dc33f4119823223ba2b4c3a30f36206449685690e4d02c605882ff0f450d360198ece81630784467834d1c1202c46c2894e924f0c1c4b0440389ca16bc201834b0aea249c3c786112526367424c4bbb952e0dfa5dcc9fb071226c23c6cf8b087d0d1e33c8346864b081c3c64137864a04da4adc49912b5077626581dc90cb07dc432405980960162334c1a90cd12a2606f92e88f8b2a243e247a3919e1e8a4c0c5a713022eca5dbc19b0bc925562d58954865b20cc1964bb5842a478254bc389152d1a5e1758696865b0fc41964aa5870e2a925d8c32b11b52eb65cd87368f2303543c84b2d965a1842599c37916652eae19083af0e4e41e41ba4ba98cc226b25d3c6ab0d85190e5a2864294f706cc1aa46c38d8629ea5d2cb4112120d52134c3a504d12e8e21c8f7e9743064414c83cc973f1aac908437f93da0dfc4d046878d0e46fa4cfcb9f07120e1c4cf4b9f93aa0e2c4d0466785760ef43334b9d837a032a5aac49f1b1d14365aa850d06ad2b762d48f0e8dab1b543944627805600b43134513805200b428944258d8a1a2c21243b7876e2b7209bc3b7026e0d5a5cdc0b323252e664e984d313850dbe1d8836e9093212449d4b978d161be234ed14b07990c5e02683168cd71a9c34e43cf879e321c1a344258e4a46f4393866b038610925a1cfb51f620d1a54dd0351d912a661d391dc8fcf0c7c82a440b889e102a26fc4df1532140454d47e58aea1f92205c40b0fce0bea54ec4fd0abe2db23f4c61716861fa22fbc2ff078e213430844df89fe13f454e40bf817e17da11fc4e5047d0e3e26f838e86a30d4448487288ebb1d741148726972b06d4394450d8a1a153c6d4872882cf059c5c9c1bb20552e465f28bd517c62f7c9428bca971f0f7c87d4b8d8c2a194a5c5ca09140e28545088a05141e107c50643ed8e120fb2189c2d106252e2600f803300f21df42304b878b4a437a575c429087d1e5611989b28c9b1e541278aea8c9745ac6e880cf17b91926324864b0c9a3412324ccc70c92334a5c2c23315d52e067068fe107992dc68608cbf04ae32525b4cc8f178e0a246584b63816a03140f34b5d852e402a59ec03b0072000a598c0d703a92cb625e860a87db1c1c1f64b27a286486c39442d381d613e2100c2d3040102c62d280b08b071a9c340432d8b060cb236fc4d3040217dc4a086df24020af40d18dbc963b01dc03982b0910f0dec5ae469d910e0c0434e80ca8f1b490c16a872688b311643c647e58b5a04ac7d68d930806139428387e50ece184468d8d3f09312be6348826c95bf014488e42f787060bda4f3ca6509a628fa4aac51d15f121461c0885085df18641774917870e2792428c38513411af635e8a4e827f05047e3813f24151dc606789168b6f2b7c428415d805205721d6c3ad13cd14861d1895480bb414402e43278b6e0c9a070c0e10ee1111e067844683a7037c0e940ff8a4203fa013c1bb004d261e2d589868edf0b3c3b7451d806214723c9c06d0f250b561b382d482870d240a1493386d624ca09ac359026922d68cd88b4848300f4120453f818a14fa48bc045122d2bce0d48f3c872f00ec77743298d0a0e5a085c32902152b8606e92b4800f068c0034ad781c6)))) (q (q (ReplayFast.packedGroup 6 0x332c25480cd184a1fcc26a846708d611bc6648223998a0f743ab4007804a332c25480cd000e3324235876109a9001e6698223196e03a464080251996001c39689590ec330943f9472d844632dc0748c810346009466584a9019a02dc35b8bc1198a30943f9881f09aa1724233857d2119001e640806b004a332c003825d8e821632111c06b004a332c25480cd016e0b7c15e80e10fe61fc43f787450e9e20bc05187350b3206b46618c6515ce311401c8cc902022f44233846f224e331492e8d4111e902260138cc7199e009466580e501c632dc6408089199201c41118cd3057a1b5c544422399920f5c0718c8101ca32dc0128ccb199e1ac412e822319890976254803f162a11a46a787f30fe21cb412e82570f9e1f8415b83f510921762111ccc907ae01c40718c810346039465b8025199612a4066822319620adc3508a891bda1b6420a8cd10a6e2092111ccc901ca009466580b50446166414e8fa48b332d342cc8c8e8447009466584a9019a02dc05a87410e961f4c3fc8e6309b2191c36886ce8113039465b8025199612a406680890e821d2c3e987f90ec2135407083d108ce1d5c669408981ca32dc0128ccb0952033405b808909aa0384233822319a5209621d8ccc8ec3009466580e5196e038466984a9019a1354233907309b21b440718c81034602dc42e8647227632c432788210b9215f4826870a8113038c6408025199603340448760884f14cc893408981ca32dc05b82bd19a60224111c45f20e62e22044c0e5196e0adc65882bd19a600940448cca804f00946658ccf095220940138cc907c6109c5e380e5196e0af415b865d19a632c43f987570e8a022604484851f4e33145a68222984b1d142c64427999e109c4124c179de61632213c0271992029c0128ccb095203342c687410e96206c3fc84d508ce34b42be85c8804f009466584a9182e1fcc3f887450f9e1f843a78027196e03942c68bc6804f009466582bb057a0adc6618cb1084e2f1c0138cc5085e306a013c90b12f615f42bf816b004e319260dc6350ab1109e65880251996306c6688427191e0a746ad4c1b804a332c33a842f198a00fc234822307aa17641fa82571091305e0128ccb019a13542358469178e33140728c25196d20960128ccb199e12a40318bc701ca038c65b8825252e19746688cc9085e2c5466248259902009466580cd0ec119760128ccb019a1354233865c8ec31fcc3f78745000e0004030465d9a5a009466580e1252e334c668865d20e644cc9044063804a332c66784a9019a01ac0318c45035a20bc3b087ef104a1354233846f08d633146648d2d0afa171c29c84e9885a3332031c06b004a332c66784a9019a02dc05a80af09d232049768cb70072306c39a80a318ca330c60b80631a9e1d2c23787f9198a309694b8c1f885e334260bc101007232dc0128ccb019a18d42c687430e9e305c5e84c1b8072009466580cd0e821fbc03184d50c6a305e2378c11885e3312573c039196e01ac0128ccb0952033405a846b0f2213546a7827f050a1fbc5a68cb10e6a028c8038c6506d6330a274c06b004a332c667800709d12b7e13f828f050a323c7d28cb089d303343a0921e852330640e4cc0f1991009606680e7178e00e4012806081d7447465840258392334c0758c8111fa1d1c3c287430e9e1d043ba80eb1902039c5e380ed196e033405a8025183205dc642896d039e111c647827f077a32c480381fb19860d746b28eb318c900960128ccd0e861d3c3a087d30392334c0738bc7007203ac64080ed196e0334059829109d2331c606846715ce10e46628551199e303c03e8ea3088e09fc56f4c0f82d605bc63280fb22053036615804304fe0a1456fcc8f0a9f3e9c65844e987c6072466984e90ead0a463a1874f01ce2f1c0768cb719920a44663843308562774662846d1ee24354021827f050a18a46478adf19610a460128ccd0e821f4c0e48cd301ce2f1c03580eb190203b465b84ad129a2b8429b854e804b072466980eb1902039c5e380ed196e23f41488c1908620092148c7430e9e0a444b648fd834606842a7cccf08f31c8c6614025998e1d1c3c287410ed2072466980eb1902039c5e380ed196e03340598025095a2b6c66484790a661524622845d025e319407889070e4605ac7498cc288f317fc3918149198631941de8f2c804b1d043e9806b15c2330c23c85330e46333c51a8025188911e620a8f03129a0f446628cc908f21d5a25bc43d19a107260768cb7057a039c5e3803900d603ac64080cd20221d040e48ccf096e068c41741c9819a03b40738bc701d632042a78cc5007240440e487430e9e32dc05a88fd18ca05bc223807d196209fc7d248fd8e861d3c3a0854f198a03b465b82bd01ce2f1c01c806b01d6320406688fd15c220bc661819f188a04045e8846d1992165c457816902d6111c1b58cb097a3020403f828502d6405c65848fd896a12c46638cc909d241da0e4c7490f5e1d0c3a78745196e0af45a68c8f190a010c751828f183211b40b5816f05ea332463281c901f62f4448384b7199d153e0768cb7057a039c5e3803900d603ac64080cd0856331c25a90110e821d0c3a48ae1105e1d3c3d78cc3034606740cf8ccf18ca31142a78c8f1d460a3c0e48b4d05e9153e08080af1e3a449c1a4854f11f9302e2a48c44980b) (ReplayFast.packedGroup 6 0x10e0e48cc5015e02dc05a887d196e02cc43b8bc7004a332c360858d0e861d3c01c80270e12033405a80af1856010c03f827f050a02ac647816b196231940fe8055044e09d40b9888f080219cc60c41c9815e02dc05a887d196e02cc43b8bc7004e1c240128ccb019a11bc0e48c6512ba30ac0b9827f051e306464780fd00a2120c11383d10c52435a0e4c0b3016a02dc43b8bc7004a332c23780af10fa32dc0558c2a82f715f40bd40ab804e1c1c38480b504fe0a140e4403d804e00946658533007a331471087410e8e1d2c3e987690f961e143fc85cd198e151c2a98ccd188a0e4c22e8cc318ca3de40d58107183202ac64082350afa165c0bdc90b199102ae2f78bbf162a05ac4838cc8807b14cc0128ccb007a02ac05484a7094a331c664842f085a154c6668c4519a2009c3838709004a332c06680b7016602d4057817b190221dc43e8bc7196e277401c86d90eb2446c07b827f050a31940e4c7c3196105ee0128ccb0bde05643a087470ed21e14435845d177e03c43c38c6482b316347258bc701ca277201ec533004e009466580b3007a056466685470a92331c6228c731a8e07220acc03d004e05ec0ac8c4482f70094665817b190217bc066819f132a0e4e299802708ba2ebc632417b8a66009c05b80b3016a21dc5e3858d0e821da40bd8c45039311747ee8c6482f7009c0acc34902063c7201ec533004e1c1c3848025199602dc05a80af198605645e3803d190221f465b82bb0266069c0d58c65188a154c663858d0e821f4c422894d07a233245f28bd508ce2122099c039196e01ac01380cd1ba218d45a681fd1fa900f666181a102b22f1c0358533004e009466580cd0072038466685ef007a40443a087470ed220bc3c282c1072612045df813318ca05ac622836d1ec105660128ccb019a03940718cb719020ef40d080e1199a339c01e80010cb903862a38825198d00f62f78e732021009e0e48cc50a9e33340bd8bc701c632040128ccb0bde039465b8027019a02cc0578641198e129c0ac8cd3057a1b5c070853d17e61fbc6228001007600f44178c19191e067407c8c6507be120c2ca803682b300946658641198e129c0bd8bc70a9e33340718c8101ca32dc01381592022392c00084790cbb06845708c0082b30094665817b178e153c66680e3190217bc0728cb7004e03343a387850e4605646614641839233142a78ccd02f62f1c0718c81004a332c2f780e5196e009c2178cd113ba1b6432087490e961ebc3fc895701c21cf20e4c54f199a05ec5e380e31902009466585ef01ca32dc013875713b61d1c3a587850ff2038458a8cd3199219740548b31077a11e20bdc17b015e02dc01380b50392320443e8cb715be30aa148c4a5199105ee01380251996119c0bd41c98072153c6668027004a332c2f790110e861d1c3a5874f0f0a1fe42408c65052233140e4846708d61d820e4c02519960334059890500fe135460c84a503910a462a78ccd007240443a587f90e861d3c0128ccb0bde009c059846f12f62c5448282908e5b303c60c46c188ce11ac9018cc88b8305bc2be8237846e31922a7c6c1178e0094665872d198e129c01380b7016a02bc0a78c8110fa32dc3f085c11092153c10680af016e02d4640887d196e009466584a70b8219d401c80cd07a61e943a887551bda1f3c3fc85cd06ee0fd44c684d70e1a2e347d888d88f4b02bc05b80b510fa32dc3008039019a1e9403f827f050a05ac65881e91506401a424ccb7191e166470f80428fc3119c01386c1178e0094665817b88d6332423792031989053e5e38039004a332c25380cd184a20943a887790f061f8c3f9817b198a053c26a848108ce11ac3efcc650ec348ac664414f804a332c06685e7173615f43b0846b1992165c632816f033a073c1bc814e8ec30334059890500fe18b4148417b82f62572360c72d004e039465b8757198a1b0432087608d83009466580270e5a038c6408757198a039465b87410e921f7c3d787e1087633444ee895719861c8c66986490d81209629985491c3a31123f0c0270e5a1d5c66280e5196e009466586d90ec310ec668475781ca32dc0128ccb198e129c06680b7016a00fc65e80610c8e1d043a587450ff21d5c36886d70d9e334a3abc02519961f4c2e6853301c632040728cb7094e03345fc84d91992179c0a48c6500da067457080130e7b330c3918cd28e5b10d438b42e389562e1a013c025199602dc05980b5199e12a401385ed0bd23204666887701d22f1c65b8089198e0b8c21a85c1804a332c0668cd118361b647f542e3804e022466380b3016a02dc0128ccb199e17b46408877178e17a4666846f085a3312044c0b3016a02dc0128ccb199e17b46408877178e02246648757016602d405b8025199617b46408877178e03a465b8adf016602d405b8025199617b46408877178e00e40748cb70bd2333425480cd0f4a1d443aa8ded0e8a1fe460d855909ae0b8c39e85c10b9a153e21d8cc48113009466585ed190203a465b80b3016a02dc43b8bc709520f5c23580890f3e1d443a68ded0f9625342de8452811302d456f4027999e009c66380890e5a2f1a003c03901d232dc0038025199612a4066876109aa353c3f88b4d0e9e1e9413f82850a9d1d860128ccb016e1d5e233846f23023312111c46708de088a396c007004a)) (q (ReplayFast.packedGroup 6 0x16343a087430eea1d3c03f8ff708ce3324292806301e231140d28a35029a48a466741d3829e04840b5818903a507560a7812083a725745e3417b81be001c01f8e2123e21d043a383bb0f0a0744268882f056a0b9418a8cb682df08b439041639632488415a86b719a61c8c57d41599c4211a41ea90bf0e85053e2bc87188287498c2b1413388ba3192083c53b0207476c2c640fd86f63fba07bc27f019b0a141478cb104f6323a05bc575024102be1a88140815b0eec06d8721009e001c7438495191e40dc7e182a1196e2d3490c8cb08157331c4a6841b199208bc32440a785823b12044c2d1098a347a040c03900a614cc1ee83db1992331c7c38d5080c703e4292404381aa2fb403f403d91be3112013c4ab0952334c45d8cce804b11bc165400780c62f1c0728cb7007a333c0218c810346009466585ed000e12a401380cd01660224658808104fe0a745a68e4b0cce1d043a3874b19861e143fc836903aa256463282e50e6902260d185ed095201bc15b864f0d422a243c2874503aa0bc4725408180c62f1c0728cb7007a333c0218c810346009466585ed0952009c3838709019a02d410382750f860d9c6328cc300da0ef46dd4063807a333c0218c81004a332c2f684a9019a018c26a87f10e9e020401c807e8103020460c80431902001c059816b02de08da031c025199611bc0318cc481030094665803d199e010c64085ed095203340208177029e33140318b0f00fd018e0038025199602dc233846b211a3322021c03d199e009c05b80b3016a21dc0748bc7196e010c60c80630ef2020413f8285015632c463281a9040e09d40b980f51da502060318751016602d405b8877178e00e40038025199603347aa879f0102331466484672119018e05980b5016e21dc6128bc6808702cc05a80b710ee2f1c01c80e9000e00f466780270e12009466580af01fa08d463281a90086018c0fe848307a202244ee8225043e18a431c827f198a11bc7aa87d107e9022601380b3016a02dc43b8bc700d600e40748cb7004a332c01e8ccf0952192c15d82b719860b546584063816602d405b8877178e01ac01c80e9196e0094665803d199e12a40668b4d191e1564325828f0e860af43a78cd30f3e02041118cc8808703a465b80b3016a02dc43b8bc7004a332c0288053169a323c6628559051e387c7aa4007807a009c3848025199615f4003804318ca167438f85a900c62f1c0b78173190230640748cb7011201440298b4d191e0acc662828f08de2a8a044c0270afa001c0218c6500c62f1c0b98c1901fa00f419b8ede80c700f4013857d00860cdc632800702d6038c640816d183203f46144043800e05ac0128ccb007a333c25480270166041c395816319860db40d78cb100862f1c07280e3196e320432785ed077a1e145984043804e001c0b5872b1986041c059816306da32c401e8ccf035e009466584a9019a30949594007804a332c01e8ccf0952009c0668043178e03dc64080e9196e001c2f48089199a331c03180a7188a02b4917810318c902b601c806b0ef21dec3a28753015a1564170807c820703a465b80ab10e5029e081854b11bd018e01e8089198e333c0128ccb0bd2333401381a9035a06bc6328c4519860d247e4400781ee32040748043178e00f46678133014e018c5738cc7000e3322099c0cd004a332c01e8ccf0952010c5e380f7190203a465b817b029e331401385c70a660564622814319860aec099417b8072207c40e88210e8a1d3c3fa855900fa0bac26c4159807a333c2a0853909d2331a0a7c46f161e25ea07bc03d199e068c0128ccb0bda03340e8803d199e068c0128ccb0bda12a4210408790361722021c025199600f466784a9004e033405980e501c632dc64085ed0346010c0438cc3077a0aec0e9877f10361cd42e3842718c9021e081926480870094665803d199e038c64085ed019a311415f87830efe1d1451a89db02b23044663403d804e009466580cd007a010c6408401029e33144ed803f0e821d0c3a387750e9e1e140bd8c65010e25ec8f881d1178e179c0728b9b196e15f41de814d198603dc11340878a9e2f1c0218c8102f631940b68c190096009c07e8087023905ee0a78cc5004a010c4ed87410f96021c0138ccb0166041c0b2890702f5153e0a78cc5004a010c4ed87410f96021c6408027199602cc0b7847918ca332408381650a7b15f44854087810e31940b5814f198a009c01e8043190210040128ccb019a276c01f895d0e821d1c8f88bc70eea1e1407281d1196e179c1de8b9b198615f40a1814d01ee3112043c16b029e3314013803d0086320420087070e12009466580cd016a276c4ae8745178e03943ab8085010e32dc3e190771962332425286a0880306840cf8cc3044f050c622414f808632040128ccb044e31140a78ccd0802331c217871a88f305dc39644018a7638721c9c65118c9053e0218c81044e31140cf8027004a332c066842d198e129c0a780e5009e32dc20087450d4232c4103839300e201b46648c65020e00121c9c027008632042168cc7029e039465b8227188a067c0128ccb094e033402784010e8a1a84658839305aa330a200c027004a332c2cc815903fa3f4a1c9c043190210b4663814f01ca32dc0128ccb094e2b843a0843b02b1089e01e8027020624220e4c43b0e2d) (q (ReplayFast.packedGroup 6 0x3dcc667862d190207042e04139808a3324003803904622f1c05b8107820e3332022c007007208c45e381391996104c05b8ccd006e179c0228c450a7605ec56d8603190205fc4098c6482ff198c24040458272332c05b8ccd0266331401c80370b1a1d043e98551199e180c0e088af190211e4022417b816e33340998cc5006e179c29d8f03029f1f644058564827304cc66284a7024d019e0dd8cc2804f16343a587f90e8e1e143a1874f019e00e401b85e709aa12a425584a5199e334c664890700f230346328cb70902009c6404057800e10bc66880db00961fcc3a2806700ae2cfa05bc037007202da093c039006e179c0b78e211cae3892029c7830e8a388201cc053198a00e45e3818919020614632819d006e05ac2f3803f023f035c70081d080a700e45e3818919020614632819d02d600dc029842b0bce035c0e887830f0a1d1408f923b191d047e734848d24f20a741548cb719622b6c327405380722f1c0c48c81030a31940ce80370bce05ac66580df03a21e0c3a280072476323c74389128097119c242829109a900e601b816b0bce012c66280391902014c66580c1819e16340bd8747199e1e143fb405380a6319401c8c810096331401b80c101ef10dc66640c180ea033c0b585e7000e16343a187470e9e1e140e888c70342333c66184bd0846219c040ccb1088e32da029c03900f600dc2d88fb8807300e40258cc502d600dc0bf81d903c231940298c451ee614cc09380c119960204066846708d6118c66440c1819e179c3018d25199e332408186690afe331c15a88b3097621ba029c1a500a6180c3038ccf199a1cc43b58777245e15f42bf8d251991014e067806b0bce332c0298cd104ba01fc253842f198d01fe0d287690eea20bc6e58fef056a0e54198835d0772330a029c1a50072033c066858d08ce11ac3a0874b19921dd43fc922f0afa423434f84a319a61b4c26c404b819e00dc0258ccd00fe31140b585e712ba332c3038c8100a60afa03fc04b199a00dc0b585e701f238bc667895d1996181c64081a3182d014e6128782809705ac0258c4500a60116632855d008a00dc2f380cd12ba1dc42c68467199633243a384b90f0a120464086031ee649740938d2d0aa9014e0b5817f1902014c233846f08da332c6648139199e165c8dd4053808a0332025c55d008a05ac01b85e7009614ec29c8cc7199e014c0bf8c81057e1e043a7807f08ce11b483b8cc880a7319401b8361008a05ac029807f0e9a1dd489b8fee80a701140b5846f1996180c640887307064892025c0370aba0d84022816b00a61f643a9804b00fe331c233846d199234b42be80f718ca069406040f782d641dc0bf8ccf02723202029c16b006e179c6a3878508ba0afc632817f1901012e1e980450bce2fa42a88419082a25346658ccf0c8e02a425a8cc90c06334c64082bf19de1e0c3c0827f1bba1d3c004845d00fe32dc6328467050a1644658403780a600dc23d804a819b16340678f1e809707540b58053006e12e400384f9023e2f1c02586f1196e03dc439404b80a600dc25c800709f207540998cc5029e0334640818b0dde2f144ee804a819b334402980370972001c27c811f178e07540b58133198a063c66383d30b1a21cc3a0827f0fa63f3466986eb019a32da0c7c1c702d610c46968ccd0b5604e466790770329047e0298037097207ba025c323139900de0998cc500a6053c664803701f2063c666843d19a206c408f804b00a2081c5e341b18266331401f8cc902d606c45e3858d019e11b478f41b1806e063c66680f91c5e333c66480530862331c256843d19a204cc6628473031206146408c650b3e035c2bf8cbd1392192433d89dd0dd629820c7c18f00a604cc2ae8443097606c45e381ef8096124423987208363063c668814f006e04cc6628cc907aa1dc4067846d02d6435c3158c8f00a207ba0c7c0370266331466483d500a610cc66384ad031e2f1c2c6846d02061d0429985370f96333c22984bd038244120c7ccc900a610cc66384ad026633140038037007e01c4039818f02d606240c28c8118ca035c8088139033a1d04667882f097a070415a80ca831f012c0a781ef006f33240998cc500a6001c6228717087a10cc6668cc70a7600fc0c78103129a2f1c3ec87dd0462351c3a5846708ba40443388c65190215f40d88036840f323c5de862b21a9074e25e803f198e008400380d7033e48947208cbd0e8219243ba882f0e460ad466180cb072206f47f78c64839301942c689dd177a37dc5e3418f8266331401f816b0ee22f1c0c481851902319440390108267014c21b842b199a331c0c78c450a7648746648103129a2f1c3ec85431a8e0614099418f829e2492097c7d30ed21054008812e82f7037c01c858d0e861d1c3a7878500fe3fdc24084670fbd014e029871881c3131c0a481bd199214f42f24063800e1d1403140539996014c07081d482df001c233846f04622f1a070c1c9198a38843a587f90e8e1e143a087750ed2320406f814f021a001c0b5895d178e06140c78c6500da06740e885ed199e03845b28c4502de1174917817b149e2fe46bc40638b1a019c5e389dd00af2ef4743805680a7332c0a7800703a63314029842d198e018c752811f03de333c0788c450a82217c87a40639996036c663816b031205fc5e38c650072) (ReplayFast.packedGroup 6 0x20464080d102ee03040088ccf097202ac63285971a4a331428b8067188a03cc8c188a50bce119c2ab814880cf165c25c806708c102ae0408c81004e30640bb801101ba3332040cccd00f2009c60c80cf0b1a02ac63281730476020400880b7198902ae666858d0e8e202c22480ab199e009c60c8597024e349469c8cc50a66145c2b1412982861542093c027183205f400840c1889202ae067803f999a33240138c190076030466585e9095201843a087470e961f4c40587f909aa119c093803f0155049e2f48cc90982331c29b8564807f33340608ccb0bd212a40138c19007601843a587f909aa119c846857d199a332c0138c19007601843a0876918723114075874b0ff2206c2f484a9007e331c29b85c4807f00fc60f40eb804e30640d981b907263202060c027183200ec23d80610e821f4c90e8ccd015733142a89027198d010e8ed8060804b008400880271832010400380cf019a163443984670e821d1c13f87d30f0a009465b8043097e04c43758313205a066c1dd81db039e3202021ccd3243a332402180898856331a021c3d71f99009613f80550181004601280ab00aa004465b804313ba3fa413f80c08087004465b80250156015431c887304fe0a14075401190e609fc01280ab00aa009c60c804301ea319403a80f3188a03c40088ccb01aa010400380cd0b1a119c235874519920f7444e8be503f6333c65884a902fe3204044876f19a6330c0d78bb281570044055887281830a147138cb0815709fc03d80070156122c5b44043999603540138c19008201ec5eb812710e50096665895d1989004666580d5004e30640208133199a010c662851712f600943a880110251010e3688ccb004e306402080c1199211ac2528042818304cc66686d11996009c60c80410182333c2f484a917e503060998ccd1996061464085ef018106160c283db00f2009c60c80410b1a03342338d2d17ca15f40408c64830b04cc3688ccb004e30640208cc7094e010c233846b19920f748e28ccb198e129c66686d1199e17a45f941338da2332c06a8027183201044ae8cc50b1a03343a0874b08ce11ac3ba87f9199201e4051842d198e129c26c85e70266333c0a4922718ca15f42a68081190104ce4ac8a351902311446f8101026505ee0138c190a66152c9348c448157323c65b8b4d08190126024842d0155012624280071f16009c8728007090a3e2c0bd85ab009105ee0038485206e013c1ee90c5082102ae663804f090a001c7c5903707ba14cc0138c19086e10ec2b58ccb19a2104401d80db094e086c0308063000a1d043f980f10fa605ec0558c450a922c4a051c3dd0a6601e4003806b085a10dc21d8cc71996334406d858d094e018c3a087f30fa6105420d80110c9205ec2628c450a92333c0bf8c810146347a0bfc027183205dc2f680c08147017c15a80a3198505ee6398d47094e01e40138c19000e387422e8f7921ea32046328cc3199e052c5f28869059e119c6698e95196d02060138c1902e603d43a087430eea1d3c040814c82df009c60c8c6502e6033c07a8007198a257411d8ccb199a12e4218860709f2331c21e83d30b1a33443a087430fa61dd43a78fcd0102334c0a686e30dd615f437b4081804e30640b980070352069c6678cc30986220c43c8080826703540138c1918ca05cc07a804110e60184093c7431b5e3cc2033d10b1ea1004e0098cc70972009c60c800701ae049c3a087470fa61e14033816b02ee227c5e340678972001c21b8cc5026613e421e8cd11e12334c37588fd01f232dc47f805900cd04ce2f385ff03a2068c667412781ae03ee0138ebb1831004e0138c190076035c7008cc701ae009c60c803b18ca06740b6855d099e11240e8843700c2194466287410e8a45f43e98769002611747818c4503822b6a009c00711fe12e40138c190ef23acc0098cb710fe0b3c17c4013833a001c47f80f919a6037466680130862331a009c19d00da12d400940f985a20b7465b8059198503760ce8027183203d406b839704761de4662814d016f15f4692405981ba3a4a022c027183203d4259853715e615f46928cc50aa2468c770403f8042001c26c92970da632dc0f58cd28073009c60c81c1036e06f46228c8118ca05b415f40379c42395c58a4027806e00e405b8133198a00fc62280f9008a332c0b78059004e05fa02cc5ad058a3dcc3084045808a331c05b84330e3900fe0228cc70266331405b8ccd007200dc2f3800700b203ec632803f024e332c21981c90e821d1c3b487850e62333c2728603046232042408bc6824f016407d8c65008a331c0998cc5024e3884255874119a61da44c8853308b901660bd8c6500b232040998cc5007200dc2f381390e8e1e142408ea7178d01660998cc5016e00e401b8007030a333c0db86030bfa332c0b78027024e2f1c255916f0462334c76a8737193e14a402c418582f6319405b8ccd006e179c29c87310ee6351c40687470ac2145401c858d02ff30a45e3417b826602dc01c817b046a3eac090417b82f6333c05b8ccd0a7204cc6628039006e179c64081390e8e202c2b08515024105ee09980b7007200dc2fa8faf024104e601f9010808b011401b80b70266104c272843e808b02dc6668133198a00e40038231178e0114664846d027231143b8858d02061d0429985370f96))))) (q (q (q (ReplayFast.packedGroup 6 0x1466480271832001c0e18053097a21ec658800f198a011c28b83d501ae04e43a087430e8a1f2c3e683f308da2f1c039886919a62ecc4a8819d033e15f46328c4502d204041d58f1c804b03d4632400f81ae009c60c803b199e070c0038053097a21ec65890110e861d3c0078bc702ee01f4223827f16d232dc01282cf12ea3342007c7431b5e1d043cc8027183200ec0e18007097a21ec6588005199201cc734854310d22b2413f816b19a6417c15a8ef504d6003c72a40538026333466780051992009c60c80071996010406f85ef178e01cc4348cd3007600dc8088bf3198a1d043a586d7009e1e643fc8cb70096025480c831704fe32c464781f51de9004e0098cce8083009c60c81770021004e0098cc7000a33240138c1900a615ec02085330a9225340508c4480a700146648013198e0f5c25680271832001c21b843b1996334406f803b00c2008403187410ef21f4c20b864910d2330c0d092b319621cdc0de81c118ca31140b68eb306f24892020c0051992004c66384ad00e2009c60c8007198a010425e843d19a2035c65e8e41004219243a088fd105e0ad406581bd03823194622816d03a5010666280051992004c66383d7095a332c06f84691c4232f43a0874b0e8a191c3e987cb0ff2242c22a82cd0afa1b443598cd309962edc0b1403f8042001c36c86d3196e2acc6694013800a33240388027183210b42a38cc5008e0f542188ccb01be1294234843519a200dc71090d70bce1d043a5862b0eea1f2c3fc8c8f01c22fe439d8c650cfa32dc5ae80f5033a3acc6e88fd704ca32c2002c027183200fc0208c8100a62f1c0bb80110862014c5e380411902009c60c8177002200146628047007e004c23380cc80a702ac0208c81000a33140138c19000e019c66580df0102031c25184c3199e014c0d185ed03a205ac0b6809318ca006c71081650e8215f4043408180ce332c0208c81000a331401f80271832020404e85330a8e15246638c45094e3c0c050cd4923d1027604080411902009c60c809d198e34b483b857d072502760338ccb094e001466283d3010216ec0208c8101be009c60c80470892388465e87410fa61dd42e6870d013a179c0a48c6500da03d40ce816d10ea0534759872f1a16140418e861d1ae502760338ccb000a331471087470f0a129c04080411902037c03c80271832001c01c80cb056a02748d08c64813b01b40ce816d17f902060208c8100ce332c06f80271832333c0d185ed1d3a014e00280531989019e0208c81007e10c40094041804e30640028cc5008e00fc0038067178e020425c847f0c0e10c427c8cc7087a334402082b50146334c59586491e1212d41b28cbd013a0282051c47f09721b8c1f0889e814337b43ee8df30e9603640328cb7062e2d5a020c03f010212e42188cc7000a331403c80271832001c0a588c31a3e333c56d8c65188a150407a804121e9020666580810142331c92f9208814300146628e210e961fe43a087d30e8a036c0408067178e001c1bb80a1188a237c02281b30282006c632806d014606a40d38ccf19860ed40a540a3894e01e40038df3056a032c2628cd317661adc15e8cb1059a32dc23390188143129c01f8081007a00146628e210e821da43a280db000e43d466786010292052c63282b500da06946f9403d804e306407880f3007902060028cc501021d0471040818a660014662803f0fa61da42e68cc70a8e05ec667406780ce01ec0028cc5007e033c0408547199e05ec6a380c2810314cc0028cc5007e009c60c8cc717ae1d043e987691e0602a456d906b1815019e01380051832019c6328173198a011c03c80cd08ce05ba033c005198a00fc0138c19008a311407981f1199e019c0408cc715b60122040c431007d019e01f8045188a07c466781ad004e3064079806b000a331402380071996004406a816b00ce12a466384c10f3a10d415a8d9f0391019e2538049a1ea1504020c7730fba3c0a002c03f004e30640028bc7014610b466380411996004406a817702e632046328bd70e8201146228a3503e2333a022c10111bd010621b803e800b0f7401f80271832001c0248485009e024c0b5803b086e332c06d80610e8636bc00284110a2a045c07980f5188a449c6324005807e10ec0038485206e086c0028041009e001c242809309862c4c8b84041890a460201fc0a1199e019c6328041178e33342248007007e020406c80d7199632dc64084b908fe2f3466380b702d6063402286ef236502de29b80271832150c6628517025102860508041178e02ae24484868143028400f91c48143480c66285930986009c60c806718ca03d40208bc7199a001c049816b1dc21d8c3ba80a119020634230851d07d615f40a681a5034e31146618ef91d5902860138c19199a019c63280f5033a08f406e8cca80cf0284667806702d6241c01882e880cf019c6658ccd00822f1c0508ccf0986165c8478cc5004e30640558c4501e63b843b187d317d23b0c66340ab8142333c2cb84c300f2001c08081691e3a0c841d5834e8143019c66584490103036c01f406780822f1c00384b908fe019c0b5889e80cf001c0208bc708fe12e444f8041178e019c667847f097233340c08c8108be17ac0138c1907a20f741f18cc5198e145c29b80a080cf165c0a84041999a009c60c807b0082) (ReplayFast.packedGroup 6 0x5ac24d8c6501ea045c28a8ad7082100460138c190076003c0038cc50856332c06d80610e961fe40028cc9094a10bc6688011199a002464084d509ae17a466781b7007d001e0088ccd004e306401d800f001232040028cc907aa145c0ac8ccb097610cc6688241191e001c3a1858d00ca07245e389dd009a0f8418b8eb10921001e0138c190022333428b800519920f54007803b02b2332c2198cd10482323c0048c81000e1f346d783f308ce11b45e390e702d606040128ee08023009c60c803b001e00246408005199201c40038431086a10b46658cd1198a036c710803708d200841ea90d70e821d2c31587cb0ff2323c4858bf90e760b8c2be867d196e334c5ae8d550992017c6678cc30b7e029a007c027183200ec009800f02d600440028cc9198e0f5c0048c8100e2040c4a6824b178e1f746d781810e9631940328ebb01ea03643998115196e083c1f08c8f009a214a009cccb01b600146648011198e25343ee874b01f5003e0088cc7000a33240138c19001e332c01d80db0085003e00780091902004c30386030c0a333c0188009190206cc0028cc9004e30640a0885b13063d64632857f175100c60048c810026180c003800f036641840f240138012320400781b3000e079a008c013002214cc0078009190206cc00381e51b120502009c0110a660024640800f0366001466480271832001c46f8045020a3a940f38c65199e168c2bf89ad0aea1982008c5330012320400781b3000a33240138c1902d600ec008803d008a050463280130c02181c6678ccb035215fc06d8c4880270024640800706a207b2008c533001e331c6668537199e004400d8908802314cc0048c81001e06cc05780091902003c0d980070a66331c6668537199e07b40b580091902003c0d980270b62180c0a0813d002210fc222835300622f1c5728ad707c21254208400f988a331c0028cc9004e306401d800f00722532007c041001e311466385330a8214ec6678ccd0012320430081b7004e306401d80051992331c1eb84ad0026332c06d80610e821d2c3e987cb0ff248843168455008e135a009ccc7001232040028cc91a72004c2be848d0c5a2f1c61287e28083009c60c803b001e311407980051992331c1eb84ad0012320466280490082333c299853b199a18040258ccb1a7215f431687e31bda1d143e7922100ca0fd433c84b68097002464081b7000a33242568e2101b61d043a58cbd0f961fe42ec890b17f2011e359857d239e334a009c009190218040db8cc7000a332400384bd1a7213e421e857d19a218b401087e3118237b43249220801f009c60c8c4501e600146648cc7095a0024640800708ce003c6658013198a012466784bd0c061f6c27c4041808e3c0c01cc7d90fba351c3a5880920d5004e622800f1996331c0098bc7000a332421b8106802731140078ccb000a332466384ad001232040138c190a86060463281a5002632dc01d80d901ee14ec030812f0e81004e2a1804f10a60f82007c467000a33240048c81000e11ac2348bc7198a013c2669037093605ac0c68c6501b606940138c1901e6331c0048c81000a3324007876b1bba1ddc58c814d056a15fc66781b710ee132c66982bd058632dc14c8cb0801f06940138c1901e600146648cc7095a0024640807121ea333c0db803b00c202b403f8740801300240078ccb0bda00146648013006e3312009c04b198e003c0208bc70012332c2f681a3004e3064003801300ae00e2025c00f00822f1c0048ccb0bda037c0d180051992001c1eb8059198a014c6668537108a1f646f687850fe6012c7754059800a3324004800f199617b401b4053801e01045e38009199617b406f81a3000e10ec03187830fe6012c0e8403982d63e2a007c005199201c40078cc5001212bc0d1805300ce027c15a80271832003c6628047000a332400484af007201843a08081198e32f429b8a35199a311421e805900fa334465b802102621922040c0271832001c21884bb086633346688c3900423114065807d800a33240dc8cdb01d5019e04f80271832003c6628047000a332400484af00c21d043a387d310163c0c6638431199a17ac7ef4059800e0aec15b82bd198632c466980771d6900e66a38747013e009c60c800f198a011c030400f801e00e4632807500b206e40028cc9001212bc0d180271832001c01d80d700c21d043a387d30f9605843c282b503a2032c25f84bb19a6331c1eb894d244216f435c845680b300240138c19188a00ec06b80610e8228d40444039801200146648027183215fc32840138076047a007c027183205ac0bb8543178d00260028cc9001212b42528cc71996003c2158cc4801f333c0098005199200242528ccb0962334c6668027183200ec80887470f0a1d0c3e687410f3202a425180070a2e0f541f9846708da11342258bc70ca201cc63281bd0e6e032c0988cb101f232dc0b58fcf21ce323a004c07d19a6003c66181a1002633346678005199201c40138c19000e00ec06b901100ce1d0c3a382bb05821d3c3c28cb70e6e002401c81bd178e17bc6328299199605b411d8e69198900260d08027183205dc020896d00b2073c13f8cb70776002203ec00f19860b240d08005199201c40138c190076035c033cd9f2021012e0b5804b1f15014e06b8d9f0271003e0098ccd199e)) (q (ReplayFast.packedGroup 6 0x356487869881a319ec10040cf83c20772066c57b0e31006e00d84bf060e1efc0ae848f12f900f6317803c818f1a3c68640378d1e13dc10d86c7154e2cbc1fe8137006d030e8bd83cd036e14ba060c3ef016f15e47d540af875e0c848c28d1322e502b6837925081530b9c17640a18cfa08543198c8b065d027e34a90d0812b309c3898c32810f1a8c1949162807b1a3c2028f5f09ce00f2040c9370ba216945f7406595ea2e5a024c3870009011e0028387010e2762022c381000901062638ffa807f1c641e18728800b00fc00289fa807f00fc0204005a3aa01147af80451d7a2684002838b1afe2752002c0451d7a268400289ed13ee051c0b38947137627f4023804106b227ac575823318d61c4c63640058082011475e800503ee0abc4cf4047808a02840244041808a0124002804122fe36344fd8bdd00f901064f780450092001402389fb00fa01045ee4047808a3af40234045808a27ec01f89ef00ca280403e8bdd1b1a0102032c04513f600fc0328081012901160228a0100be45fc04a4045a2fe027c34987150aba1c5c36889f113e601144fe8855137627e433d84d3239a27d438684fd0156338c0548b3b13d60d6c555817913fe0bbc4f640ab8e2e24545758341068a2d2204fc04504561a4c4fe809f01531c54868910d014f42141d7832101460d5c1638988814744441d783210a1a43e408286d4814319ec4dd409f93d608cc4dd409593fe27e4448800513e202544fd868309ee27f43588619013e27dc1e591cd13e9027e44884f70d4633d442889ef0736027636388c10bbe23ca04ac9ff000a27c44f98293007e27dc4f7910d083a2142043c183133d02064f7910d13322142032c03f00c901fe342871480fb00fc03289f900fe3ffc2bc80470aba27e44f9910d051a0c9c4f8406593de0bdc4f7857b0e3201f41ad403f8c5226ec04389fd0cf2020403289f1007e1ac404a835913d60d1c41f88411066218c8a689d50d5a1b7416f87e913fd025601f86b11376021c4fe86790c2a224445c871920a627b42bc89f513e61c3427e87e713d60e94044c351005e33da01fc6291376021c4fe867900ca27c439383a3007e2754691837e810f26ec31488910d1a497c04389f100ca19f45008d950d8a0ea45854087969627d46c689f30d1a1c542ae8a3313f2012404389d51a4635fc4d0817113ed021e4dd867d007e1ac414389fe8103012403289f080fb27fc428807d0c2e22442d883ff1a4627d44f880810d6215ec5f781cd0b76448c4fb408192a61c9439386bf0baa0ed41d7889280ff179c03ec07d00fe443203ec9ff0c2e0ebc09a87270e5227bc35885bb10a20ebc19089ff03061f241b88d2313ee05142c289f080cb02041d189bb13f604d439389eb0d620194013807d1b1a2d0c4fe407d80ca27541d187270d6204d44f589f307e2019c4fe8a330d8a27fc4fc86971401019603e806513e502064dd89fb0102009c03f89eb00ca27cc4488fa90af2363450089fd0c2a021c4fc85ad08ea24f45f789ff13ee27d42dd86b32245021e03289f31b1a27f430a8fa9140220ac1004065912201944fe858314662d2c50089f913ea2f6c146408193f602044f983f100ca18cc4fe883914662d2c40189f9166e27d2040c9ed137627ec03f8d8d13d627f47da88310f7220f41e7407f912209a203ec135074627ac39389bb0d6224a403e83ef1f5215e46c68a011f5627f430a820113f216b4058886480fb0e8c39386b100ce36344fe4067868e3ec482e40658c2a119c1f881cb106220f403289ed07461c9c358806713d60d1c4dd406799d22ba44ff4065912209a41ae861513d61c3c18f873909fa13fc4fa89f702760dfa02bd085075e15c41908f0b169217543938afb224e02d416b805680c742148308dc280c343fc31f405f80c21a4427886a30af6017a030c6a30d1e1c542fc872080bf2fd4379405987420f3202bc3ab2085009e10b802680a7176c394404f84e20e7c1b94049940200160028e3c808f21444f740058d4a224402386e9009227ac340872713fa26ec5758233000a0f041ad404b84660012023c0491a1a1a9444884ef060e0c2c1408047066627ea024c04b21a227bc0248db91a462142024c0490096434444888f10d4a1bcc36383010b6d012e37490890e4e0ebc88640499122254c654885906022b62023c9eb13fa18a471e8303049226ec10b82210cf208cc34a8c9680830eec02089ef1b1a01144fd8a3316961a3436286cb1402011c886832710a1011e4ff89f90e2a15744fa89f313e2134c59b837905261ff44f689f710a2209c8e186ae808b1a3438a8a3316961c5c02289ef10a244344a4835a808b434402186ab13aa267c1be818313d9010e30f83290c79010633689fb0e4a16ec1dd89f311222d2c51989f513f22f6c428910d05ee0fa42c189f114022cdc6c18940807f09fc393837d13da0e8c56c403d8d46263c22083e7128500ee2bc8c568027463c0094039860e1a9c1d28ab520c22cbc3df81b7064a206201bcaf506023e6a018c6b305e21ea2013c9e513f608444e6402598c2323464c8ca11c663102009c31111ba3cd2008c68d1261003e97c832b23b100267688558800f2d645be82fb16fd00160048c810022119c0038cc5001e10ac6658005199211ac5e384cd07b6013c0138c190076036c03087431b5e) (q (ReplayFast.packedGroup 6 0x4a610a8ad2824f16cc69a899e823f08a413c83cc80a7029c6c58052822f0e1c89541158d2a249a029d0bd00a636246bb800d94ae295433c80051412295c52a800d14b101ee6c280b080a7014c03d8bba80a701ec3178052820b343c48a82fc80a70e8c029853f06e902ee1d4884c81630014050c37b009101ee6bb8105169602c408291cd000a04545398a6b1b1228446c487150176292c10a87150cea02840868a3f07e20dec319804910721fb408b8a6513ce11c423b807b130e29742278a70822f36240ef40a1863608540508fb307e21ecc41b8b82822b2b8c6918a84820b02c438a868d14ad03ce067872681bf0b6434e40b19aee0014058838713d2001438a8693016236241c3867513ae00344f240b19aee00146c487150cea1a4c06f80bb016229bc69180f3071a285410a870f063608cc19a912f23c21eea079ca15225e32cc03340b19b121c5406f80bb0d2619d46bb8005016200340828d2301e50416119831b0e1e0e3419a87bd10860bec53640fba336098a079ca49147a04ec3948a5b0b7613fc3b28a6c8163362450780b10c2a162441988611b1203cc3598a1281e7362436d8d2317cd037e38a86930cea35dc52c80051b12282452a800d84660c6c3878615042a1624418883b0f7220f43cb83350672194c32a825f03560b2435a82f3001902ee6378503163610bc07d40a990f21aea03ecaaf13fd00968b983af19d242140de8bad0e4d008e4cb90e300fa13942bd8451019a008c05a81e306b60cec1ba402380fa438c27285af0ade17542bd8451019a245407987070046020412d81050176126424b8ea9087e21dc797801f20f645540b5919718aa0d6c19d82210152009c01240bb80fa16bc27280f30af6114487180cd17860fe42038d190d5a037c05d8fc11b9a0dd206fc081111e225c7ec835b01be1b0a082d20902ae10fa079c5d7172a183203ecbc30b5e13942b780810bce21542bd88f7132e23ac68c8b010cea1d9c2ea86ad073a045438586271f1210fc1ef80f3040a40d4082822115261bb403e41159a321ab411085af09ca15bc2bd8767073a265c42a8675160223ac47b8bc30102179c3828513093e4a4c553843f092a2e3c084819722ce041403ec3c5014e041c42386bd182628741bd807c820b1ab462a8221014e02a401381051949041e42b825704a23022082ccbb16e2211c25683d7029e1052081c2d115f104060da8dfc81f7140c18640f794d626c45c28a0e81eb0e8c5558d850e4e02d406781e681e71a4c7a44049809228842bd8049144200148868bbb070e02c44ec40499776289c0798049144903ce0798b4b143903ce44d80f514461a0c51480f30d5620d46918f3f143628641f7810481eb179c08080f5153a363450d40498092287c07d8a1d0a0216f40818a2301ee2864149876514363ea451441038092287c07d8a1d0b7a140430c889b020628a43b28a190d2610141368d23081e3e343544103943a226c27b803d0d620f2c50c40fb8092287c8e680fa82032864691804681f703d451180f714320a4c2278a1b18de0fbc317893f0d6628a2024c6470b56012450e8af10bb6451c31789928183451c22f40498b56012486280f2809316ac511804913b2348c86d8a191452134c359841f025a030450d40f79a4603ea07ac0f701ea45fc51140f7800a040451080f501ee288a080c1031452286c08080f51446179c053867b144a3d7c50c810507de3cfc3558046820b289c0028389134a179c6b08047089e434c50f4103820203d45118a27007a28640818a250c32017c51086a3113600141c489a509ee1ac41e58cf5143d040e44d868282032d3c50e40f5820203d45144101814e19d444d8679144a1c0c41490671b2a1b144ec81c31616285a07dc04913b103e62f087a1165e032a07bc387152e208c4ec40f58cfa029a079c5e7008d00c633d803081e320c441e865481d70e244d440e1876a2d2206fc35f03c239a40ca40a793a200141c089c106f626fc1c4899d070e26e406f89cb026a26f418d8087139a0c9c4e18617014e271419180e10cea3aac4e384fd0e22157c82240a7810e27341fb8d8d014e273a070c0050712267404389cd06f626fc06f89cb064e270c1968f4510c220e44018b37138e18bc5a589d317321f544e740df800a0e1c4dc8389133a0e044e0857b0161021e002808707120e1c4ce8823137103762bd90bc81af1a4c06b4087810e3af44674087919e45fc4e291cd138e021c4e186d113962e6485e855d01be17c4413881113a2252c06e40df939616f406ec9c921a626e40c18ad0810f42f404391cd138d029e05389c70ada274c33b84670c2a1acc06f89cb173204b434d83ef089e037206fc5ad23c60b145d183ef0b9e16044e440a78af2274406f80a71395037e4e9846717321854359812d07960fbc06ecfab1391029e4e9888b010215dc2d689c9068614042dd876513a1021e4e986a30d1e021c06e80df0702239c277837b156e029c3118b1e81bf14cc556838514ee252457e40dd93a61a3c38b808706b502761ad87da810f02741e48086813b0e6c06e888b013a13da06ec03d0d1e1a8c4f183c90d1e1a8c29991c114a6037445484f681bb1a8c1e4868f145a0e6c01e853323821f043648a531152082446088dd11e606dc3df884a81b7113c79d40d985fe0dd206bca3317bd) (ReplayFast.packedGroup 6 0x56c3c9819507d2424c8c080b707d201a44c3815b0f26025c7cf91c50b56056c0ca8987162616747f98709056621e41b840018002002e49a892306f22472000c0c9011e09fc04d800b00020294034806d00e201bc8b9805d22a231c4150829d0532022c1f08c63173e31d43148c5d1a1e319c12682190f121eac1df82f4811701a4064805d01ae035202ec0850116136c67a805d054217741b983b10195035e047806d00e201bc8a88c7105423d1c1f0806d00e201bc8a88c7118ba0a6463a83bf12c6259c4b2829312e503564b78381127103260c380970e4101ee03d80bb8af6004a056c097122501ee05688b71162025c05d80c9114e3d1c03d40c9802615e449540bb800a01c40368f93102a1fac009855d1dda0fbc40b87ff09fe01ac088837b1132221409a83e9112a22848b08f97117a23242b9898f115a184c31840ad800a025c67a807b87122212032caef0a41016e1c288cc808338b41594035a29e010401a405387da225a026c61f084900fe36280648067075c1e640139b161c54349800500a6004c01983bb1b12029c0268d770e2a19d403d80ad007e085438685331716016c84c831b0466229c51b8a4f106220e4419883d105a21841c48df90caa14d436f403f815a362402980a7009a004c0198d770e2a19d403d803f0a662e2c5378a3d149208cc269855f15d63382056ca6b014e013400980331aee1c5433a8a73042a292c51f89e707e20e2466b847680f700145238a6514c6016e38684fd0a6608545c5831b1bf100fe02680131aee222481682d300f500ce01f801300b63eac019871900a614cc1e181d71a9500fe6c5803f0066016c84d87a70236396c4778d8901be082c0098273007e00cc02d909b0f4e046c72d88ef1b12037c1058f470a0e014c29985b5027e029c08f829b16b6211a02dcd8901ae1c6438a803f0066362402985330b6a04fc02680a7085e211c7a383c70782396c4b8811b01fe0fec08c903511ca02c201fc03f00661c5431b8f46807f00cc2da914904420d34820805b1e8e3b5415280530a66362c5ad803321363d1c3848fab007e0f3462d8569216900fe21f8fab00a614cc69c803e80b71c64820834d0442452401985b500aa08940fd81fd03fe2bdc00b8ed5234a016a020c1fd03f640546af40338066260405380531b1200146c5917f071226c44d689b31336268a019cd890082035c0194041802601042d387150e32014c2998b9b015a0f046a58727037a1ba40e28373016102b638f8d271b0a2eea019c71900821c7c02985330026169c5cd8d271b12486c0198d8504c60452019c71900821c7c02985330026169c5cd8d271b120f0407d80bb0066007c0a980ad0a5902ee00980410b4e1c5438c80530a660f040268d4b047204b405d8527087d02ee0298533025a004c02085a70e2a1c641e0804d1a9608e438f8b9b1a4e10fc056c0130e2a1c64029853317360f043938f190d62352c0de85bb009a029c7c5864d056226b44d38261015a26d2020c0bb0e1201046ac80b081772b34295811d168a362c8bf8d6a808317d45668fcb0a55004e00985ad146601340298533217a0104064834d2082315c394897f16b602ec21f404180a614cc6c48a33002616c406a8b5b008200b4187892d074617f42eb83cd11c6267a06ac719217a1c5402680a700a614cc6c48b27002616b42d8812114662bac33a85a5108e0f1c1e080fb0e521c9c58285fb0bae1ac421f88e307de246406a864d01ee268c03389b2819316b451985fb071e1a4c1a68c57025a10fa009c0c90c222cb485e8013208213cc1108721054a23741e6401381e2032402985331b121c640948a33014e041c42383c101f6004a083cd8901bd004e064861109e6182c3b687190bae17dc00940f18192170c30840c9a17a1c646c48a33000a032408280a08193362438c8053014e28cc2998129078e032407880050786211c3908221024e0a7c20488e5014103c6019834d048e211a064c719025e00140f083c71466029c02985331b12104c064812b069a0f94083893124de094c60986750e2208cc10a80f11f6904ae51980530a6604aa097c1e10e320f1c6c480530a6604a451980a702a62f644388247108e24c40969260825704b421484e10c11032612480c91875049e6c48719078603ec026834d18ae10fc3018bee81af362c575404d800a01342d78d351b12014c299804d0b5e04a409380d7025628cc4cb88f709ca078c2018027025e4824797801f07f22512097c121022e2faa095cae3009904a64bc921b0c15035e06b804c824f035c110404d809a0366094899e809b1ab406c8d7f0252049c02985330e2a1a4c346847d069a41041128fd5009a1e8c095843f09ba23cc46e8d270bca0f340de829706e62eea095c433161903663568b1d1afe04a4095812700a614cc6c4812f24362e6c693813301b204560538053079a211c02088dc81b31c5434681150e320f0406c413396aa2e02097d0bd025d04c6907914b055904be05380530e32362438a86750e521c941e08277020e14cc609926f1c220854388831b0c2e24ec1c4883109be1ce2096cd8b1e5d04ae093812102530fa405041278b66029c0298d8922fe36340958d93021a13ec38a8d350cea049c1f48129159e1c4418d8fb30f661ec441b8739025a29ac49d8a70825b0c6c3af861914d9)))) (q (q (ReplayFast.packedGroup 6 0x1d1c7c28bd68117114430885ad082101362bd804d0116039407680e9060a040c896861115960ac46c585ad0ba602fc38c408b809a040c2bd80131aee0c52026c67f01160aac4c5804d17de175c04d404d89e615ec05a867f0ab60132045c57b0e32004c045871f055a16c42d7867f015601bc06180ad0baa148c39240c38af6004c38c867f011602ac38f85ad055a28cc05a80e30c1e174c38c8013017f020481f835b150e0192056c0cb10f63b02055c0e70bf61ca439284bf014b0edc1ad408b8af6022a049cabb157e1d945604053873a014c1ad408b8cfe0d0c2ea85d7011602d412d871900260d6c674910c811721dc58380ca80a7014c070404d8e2a1a540268d8b1756004c6e140239466008a043ccf31b8502162d4800680db1aac02fc6ff0025016e5238e050009012e2648ee8808703ac002403b8d4e2cbc07c85e10f420c24042878b0cd500ae0568381110d00461d180f31259003e19086650d9900360e38013036a003409a83a30cb624b439383c70e26180415c85730af2244406783d91d4a2d8c0719087002203d40078985231224cc0438121179628bc06986bd225649bc175828b1899003e32d812100260e8c39386b10e261574007827f014e28bc0698c130d7a19f433780bf18550046009892d0c0206d448883d9026a196c1d18727019e2d8c8438713078e03ec00d80a5001f0884049400d802600ac3008011036a003400d8693239a29ec4a3805f01560f0c1e384cb15f6352c00782d316c6434c67a8a9f126218ec220400d802600ac30080110ae6016c57588a9001a0f0c3898727160a003c0538043069a00ec22082d30d9221b2021c3c51261003600880130ae6016c575802b0c0215e438b87db0cea029c5c5804b001a29c45328a4b00da29aa015c01100264184394897f200a0f0c38b8675087a092401580430d2a15cc2bc80cd1326029c6a68b8b228e2d34025800d04423efc4ad8a7114ca292c036ca9d147d010e021872880571ca41e187170876004a008c01100da1ca2008c01100da1c9a008ca990022022c121802b078a23a46fa81b50d961c8c061887705561b0a045d0d10cbe4222008c01300220d641d28355168238ba008c0130c0216ec0e3806d1b2a1c9c04583c50186497c3898d8d00222e9c37f401182421574053801101a6083435e8e11182619f449d8839105a17cc54740939262029a045c26324bd01b61e1925e80bf1c9c021c3c3128d00f61d188b51b0a022c47640379762119200dc043007a187c34880d500361c5c1ad805f006d018686980d4807b1a4435580612426086c00d805f04fe035c8bf803d00da031c38a864303d210dc7cd906501e201d401088d1012503c6141877c818f006c063403d81ae1aac01e872081af1a4402f801b2332343402f86910d5618fc909801b0e2a0ff414184371f360c24151870b168a04245ff819081ab006c0058dc28127000c5fd8531180d00f602f917f007a16e202ec05d037a213a03dc6f50e4e2b54392400b8d22002c00d8d0c8083177c394401d9522490c00e8093008100de8cc80368017473400540438d1e017c2db86a323820e6c03d80b10086057c8c4406b80d616da064c05f079216da05bc3a709d902b65998b24814b07cc465896a80030004773409f80021b7a00ac0010029026e2ea825a8017017c8bc800b0049025e8a281308113080c833407b8a4249c448d4071836a0ea43df406f92a60d6a032ce75093e09f2026c0131ffd001e0038a610d2a013403786a50d4e2d1c317885500e2084c032407180f601c40fb8a5280cb001442a8fa90fb618bc04b809f013601945828d9514a60222032c3c100c9026e0598b9b20ce2444044409787022ddc5ba8b7316de023e14a8b3680df0134037408b935e3612037d1c10c5e3ea442a806f013e294c9358681000a02265918b6709fa297452d8a0b02ea2722038cb6b13fd01be42a807b00de01147d48d770aba18bc59c896916ea2dbc5b9845916f21a0483a837b0c2e01c45bd407b9f4627fa037c06f145501c63fd8b611aba00945ac406f87020e144468a8c809b01bc48f804d00be16da026c69100be013401b8d0c80df006c021804906fa2782021c6a30d2247041cd852100be466c1408a5280371a8c34891c1073643145f8896b03e6086c46e801b07f9008e01187e50241001e0028381000e28ac009857300de029c52288b314a2282c27e8711063601c438b807b14be0e244d6895f0266010c52d91591e45010e2b990b3008610b438f86ab0d0e11f40cc407b802615cc03780a71416291452884fd0da229741c389e102ea296c4c280a080e3282c346871300622972037c3a521a20d64346802f8e5200bc5538ba480b70e948448359011100c6575804a800f15e46c68013000e2ce45588b510da20de45948bab164200c44ff40078af2004c6c6917f0da20e041bd8abd16f62de45b0805b175620c441e800680db16a4757406b8bba177c42c40698d4e33d4548405d897a2e7202cc0c50742055402c8193032a32ac80d837280b719e484c400ba2e6163c8424001800201ec00588d30712248a005c0010702016a000c07b015a00040058383120623e2005c0011206248a000c00b07d201748a8800100d60174038806f179e1e4c1b5806d00de1ca439385bb0d6222c445085871189017600085ab0016) (ReplayFast.packedGroup 6 0x141bd8049014e0e241ac80130e261574016812113460c6c5a98bb9003e04143ca89b30cf63072023c0bb000a0dec02340578306012202ac37b0009014e32d80b08097004c2ae802d0a3e386402686bc8083472c534403f8a0a2d4a01cc075007100f6309921280772c14882400780564714003403980f200aa01bc145235a0092016c5790025001e2ce800680571684003402988b6001a013c595000d00960ad8006804316ac003401f867a01b200ec00306e900663878d7c801b075c02c400b9756000e34a800b003a43440068b2f0012370c2db894f07ee00ec032800b003a434438a80030d4e1bec080801b001a396c1fb803b23fe11f43ad40038036002c00e8009003e002c00e83090006238407c40038016007418486a72382000c0068fa906022e4c004803917fe001c6e18a8100562bb453f829316bd000e0068fa9001600745978003048a0024184803917fe410472d8018801b3ea4005801d001a1a9c004801fa1a216da006c00b003a003403080c8801b007c470800c8033006401481250042234412780a6803f003400588fa801b0034005801d165e007c39485df15e9007e0058aff0039003601286fb003e0034004806a804b0034005801d001241842db401f8016007400680c90732000c00c802d00e601e46018429093a1044220400d8df6002c00e800d0e4216ac06a88e0801b0c241cc83b700820c02005c01f001a1a9c00586f30df61b1c18083b30082003400f86a70df6002400586f30d8e0c042f180250079003601380371a1a1a9438f800d120100de00485b7003e1bec31283a3231224b4185919b00b9009e0048183075e421439383ad015d007e00f8027006e1e6c49783211a1900de7d48009003e0ecc01390db0e4e1ca437585df12c216e2013c01f076603145c98658803f189457a800900ea01dc01a85b70017002c470401d8d2a1c5c1ad8fa90d2a00fc273803f0e2e0074025803724d61a9403d86b1111a000c575801b0df607cc18587210502009c2498091003e250a013c12109320fbc053802724de304c129867900cd009e110824f004e0954604403f801a004c00e8009007e02cc5c9807107521c9c03e86e50dd61c842dc86950c5e000c02980bd08820c3c4a140538d2a18bc00d8003161214947cf8942807f1f6c34a804b003a18bc00480b7001a49ac00d80030bca216457a80cb0e4a00fc37d80ef00a6246404c8b030881014e38f8083151635ac85387ac803b006c0018399003a014c56e80550d2a018c02b88fb013a003442c80df0442243446e84f50df203bc39180830a22166a02bc05311f6018c34a839900ae13d4460872711ba343202bc06900c61a5456e806f00ae1be4391809d00fb00341e6405780c60e6437280570e4d01be34a884f15423432034c0630d2a2b7402a805307321ca44bf86fd11f6015c38f8b3480c71a542ef8399017202cc4798d0c80af21647f6405597620302029cadd0d2a014c1838d0c80a700fc27a801d00d100fe34a803d83e6343200eca9b0eba1a9c00e87290b161c8200ecadd15361d74764826f00ee07ec01e8c050e463f1458b86a70a1e03042cf85ab003a1ba4686403d873223740098d7f001a1514073833e8007365401e926d0006022454c803e807b1b140018b110d4e1a2437a40038d8a002434590ad0006160c2db40038d8a1a2c8568fa90036191c00486d100ee0064014807300f2008482081231242234460a8c31186e3084001828903ea099a019cbf1060e1a9c27184f511ba1efc019878d003a09c401e40338e4200cc0c688ed18bd014600682a70329008e27d84ff0046001a026ccf5000d012e58288890d8e35ea01ac3a306e5008e2d5815b11ae1b8402787c70296255200bc573002500262bd87190e2a004c004835b0d2a362c02b85ca801301342bd80130e32002400b807301563b5200bc0171cbe1c9439381c3009a15ec01190410102002469c801315520ec404340238012005c39285fb2189005e00480230bf6431401185d30bae01342bd87190e2a00241a6843320821b9c00980811b162aa421c823f002e01440294017801201342bd87190e2a008c21c8d8b0bf6005c37380130f1e0d6c8ae800517562a52011c0170af61c5400486e7097e1c6400987290c161c7c46a84f30149005e2bd871500121b9c25f804d0c0618144bf8343208201fc3674009809a037482080090af6013438a80dd069a005c392804b00260d0c2d8806323bd005e2e9812c801315ec21f804d00aa1c5431c8719069a022c1128d4109f607e40fd81fd03fe4524820801300de09fc04086951b16008c20888db0b5a0d2c49e801706c63b542dd85d5015202b40b28035001202547c2809317922f4c5f0825100f9024e0498c7b12ee30ba049c07d0126094465a8c6919b2311c15b81a5095a14ec3eb4093984625dc63b407d800e274c03e8381012502560098be318fa02545fb817314f100262bd804d0e321c5421f86392082015411281fd03f60d34011841103fe005c2d68ed5015a022c1a585d50152004c04088db1b161a540fc827f01360022056c55b06de1422004c5e7167a0d6c12c83310d9e2e443c88cf119f6002466f4023809a15ec38a86391a46008a04dc57b087e013402a87150c720d34045822503fe41042f384110a2a16b41a580171daa175405485671016)) (q (ReplayFast.packedGroup 5 0x8c1c38fb313be043400f80071496102c526402580463af4008802d0085008e008802d0046010c008802d01760fa469181be804700440168a37002200b45248011005a02ec52384d300460014009855d06f601248ce85f1000a00b400882150cfa209c419893b1499008e0168011000a005c1c48a7d158a0dec55c8aa500261574008802d0176291c1f48ac309a600dc56384a1009a0084028401180a60d640098713000a00b401f80bb0222029c014802b00221aac00680970046016c93789a70f2a26cc269867b19c610dc31e8e110c261acc0684023805600443558029007e04340268023006a0fbc012403580a60d6450286ab001a28fc3878005063613fc009855d208a1864520402380560044355804d09fe00a40068005007e029c05d8111021a004c2ae83bb004600941f78e1906f620043fd87fd00921cfc407882700c619ec205809f14cd0096355801300a61c4c10d80050c8a18f410e87070c420dec024914f09d622ac1e1810a804700a402980bb0da20d64009855d141a2f9c00b8a1309422822008c02900a60d640128011140a283c1f88022804b00a4002803f014e00b405d8111002615741dd805b134e304c1f8867d176a209c430809e8023001400880a1007e02ec5318029147a00ac086800709fe00945364007800e0132012c4d300261574227919d1101001e38f8053004a001c0c981970e120a8483e4011805600a400280a70176004c2ae82150cfa0dec02480111476472400384fb16da299a008c005007e029c10a837b009219f418d802b00520434009855d0072228c00b8a3909fa142c51f83a303ee24b40088a99063206f45d080348047001401680a7042a0dec024867d005600a4009855d0c6620e440180230a3100e61f891c909a60094010917508ed00ae01f80bb0072015402b4029805200aa01cc02d022e0012015c0bb01b20012014c03f00a60014016811106b2348c69a926f010a13fc0148c131c1e001405384ff0636185c79188310e72005c38889aa805300140298359005a348c937831b014e007c7088795136619ec38788be801b014c1ac805e800f008401c8d23004a003402787c70056001c01480ca807f011c00280130aba029c05d80591a46018401f851b0e0213f45a9801714a900fe002837b0092029c009855d10021ff441b8827007e298c51e8065a33a2502030c04700b2348c05d8053000a0dec024801306b2157486286ab004213fc6c088010ff620143fe873f101e1edc41380610dfe018e51f91ab14e1018602980a7000a0e241ac80130aba0eec33d805d141a027c502405d8026014c38980051f66447c6ae405980a6) (q (ReplayFast.packedGroup 4 0x140588009000e1c540018321075e028c58287270e0a195c89c8ce880130004003871506821c9c32f82db0039001e2b980b100160ebc84283ad21461c9c0038027001d001e004803b0e51000638c80010e2e15cc346802f075e02c2000d25f008a001c0538031000228c2003c001140500161ad8001800a0e240018001000e26da000c0bb0002348c44680070f890006000801b002600142ae800d122e0dec0468048801b000400980530e2625ac01981f28003007c0088007000a00b45278a69000229bc10a801714b2023c53a4001800a00043d887b5100600340c180a0801b014c1ac8007142a00b452780130e26001486286ab0042003402584ff14e60fbc01e8d5c800300140298359000e285418d8a69005a293c00f816b00261c4c1c389e9218a1aac010800d09fe29cc38780010ff6012c1f780172426010453a861301b500063878011046613fc35580050636203c3dc805d1aba006419c810f0226186c30e81ab002a00043bd80fd1c35007e003800314850046003800313a5001e008802d008600b40088053004a28dc1ac8a07014e008c0028007041a08444ef8a4d218a2e7c010840b1495001e0168011004a28dc05d8a47000a004c2ae837b0092001c3da882d00c9001e0298005005a00440128a3706f601241ac8a07014e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35854 : (runProg 6 (evenMask 217) (s35854,get4 s35854 0) p35854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h64 h68 h76 h84 h90 h100 h117 h124 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4796 u12 12) u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z7070,Z1746,Z1746⟩,Z2487⟩,⟨⟨Z270,Z3955,Z270,Z270⟩,⟨Z1077,Z4923,Z1077,Z1077⟩,⟨Z1955,(R Z7413 u28 28),Z1955,Z1955⟩,(R (R Z2690 u36 36) u60 60)⟩,⟨⟨(R u65 Z424 65),Z4202,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5243 u117 117),Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R Z7743 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z680,Z4579,Z680,Z680⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5738,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2316 u46 46) u61 61),Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4819 u12 12) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1794 100),Z7116,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4007 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R Z5059 u84 84),Z1112,Z1112⟩,⟨Z1976,Z7513,Z1976,Z1976⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4262 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1274 121),(R Z5319 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2171,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,Z6898,Z1582,Z1582⟩,(R Z2346 u125 125),Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R (R Z4855 u12 12) u76 76) u117 117),Z958,Z958⟩,⟨(R u100 (R Z1867 u68 68) 100),Z7204,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,(R Z2610 u122 122)⟩,⟨⟨(R u71 Z328 71),(R (R Z4030 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z7586,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z544 u76 76),(R (R Z4299 u90 90) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1372,(R (R Z5348 u90 90) u117 117),Z1372,Z1372⟩,Z2207,Z3351⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,Z6948,Z1637,Z1637⟩,Z2408,Z3606⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u3 3) 4) u12 12) u36 36),Z3827,(R (R (R u4 (R Z163 u3 3) 4) u12 12) u36 36),(R (R (R u4 (R Z163 u3 3) 4) u12 12) u36 36)⟩,⟨Z1023,(R (R Z4880 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z7309,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2649⟩,⟨⟨(R u7 Z344 7),(R (R Z4128 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1183,(R Z5203 u90 90),Z1183,Z1183⟩,⟨(R u100 Z2061 100),Z7623,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2905⟩,⟨⟨Z644,Z4411,Z644,Z644⟩,⟨Z1458,Z5513,Z1458,Z1458⟩,(R (R Z2264 u12 12) u36 36),Z3390⟩,⟨⟨Z800,(R (R Z4776 u12 12) u76 76),Z800,Z800⟩,⟨(R u65 Z1695 65),Z7022,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2444 127),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4804 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1753 100),Z7082,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2501 u128 128)⟩,⟨⟨Z289,(R (R (R Z3978 u12 12) u76 76) u84 84),Z289,Z289⟩,⟨Z1082,(R Z4938 u90 90),Z1082,Z1082⟩,⟨Z1960,Z7470,Z1960,Z1960⟩,(R u124 Z2697 124)⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5261,Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z7760 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z689,(R Z4635 u117 117),Z689,Z689⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6886,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2321 u61 61),Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4823 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1817,Z7146,Z1817,Z1817⟩,Z2560⟩,⟨⟨(R u7 Z315 7),(R (R Z4012 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5069 u84 84) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z7520,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2815 126)⟩,⟨⟨Z493,(R Z4272 u90 90),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5332 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2183 u122 122),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z720 7),(R (R Z4741 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1589 127),Z6918,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2382 126),Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z4862 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z7223,Z1871,Z1871⟩,Z2619⟩,⟨⟨(R u71 Z332 71),(R (R Z4039 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z7591 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z2860 127)⟩,⟨⟨Z615,Z4314,Z615,Z615⟩,⟨Z1379,(R Z5375 u90 90),Z1379,Z1379⟩,Z2222,Z3357⟩,⟨⟨Z761,(R (R (R Z4760 u12 12) u76 76) u84 84),Z761,Z761⟩,⟨(R (R Z1654 u94 94) u128 128),Z6966,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2425 u63 63),Z3613⟩⟩,⟨⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z1046,(R (R Z4886 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1925,Z7327,Z1925,Z1925⟩,Z2658⟩,⟨⟨(R u71 Z368 71),(R Z4147 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1194,Z5209,Z1194,Z1194⟩,⟨(R u100 Z2069 100),Z7638,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2911⟩,⟨⟨Z651,Z4440,Z651,Z651⟩,⟨Z1485,Z5551,Z1485,Z1485⟩,Z2269,Z3422⟩,⟨⟨(R Z807 u76 76),(R (R Z4781 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1703 65),Z7038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2459,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R (R Z4808 u12 12) u76 76),Z875,Z875⟩,⟨Z1763,Z7090,Z1763,Z1763⟩,(R Z2506 u128 128)⟩,⟨⟨Z294,(R (R (R Z3988 u12 12) u76 76) u90 90),Z294,Z294⟩,⟨(R u30 Z1090 30),(R Z4947 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1966,Z7492,Z1966,Z1966⟩,(R u100 Z2704 100)⟩,⟨⟨Z459,Z4235,Z459,Z459⟩,⟨(R Z1231 u84 84),Z5277,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u121 Z2128 121),(R u57 Z3034 57)⟩,⟨⟨(R Z699 u94 94),(R Z4659 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1555,Z6890,Z1555,Z1555⟩,Z2330,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R (R Z4833 u12 12) u76 76),Z924,Z924⟩,⟨(R u100 Z1849 100),Z7161,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u71 Z319 71),(R (R Z4019 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),(R (R Z5080 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R Z7568 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2825⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4284 u90 90),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1341,(R Z5337 u90 90),Z1341,Z1341⟩,(R Z2188 u122 122),Z3318⟩,⟨⟨(R u71 Z733 71),(R (R Z4745 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1594 127),Z6926,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2390 126),Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z976 4),(R (R Z4868 u12 12) u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1885,Z7244,Z1885,Z1885⟩,Z2632⟩,⟨⟨(R u7 Z336 7),Z4068,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5194 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,(R Z7595 u28 28),Z2038,Z2038⟩,Z2878⟩,⟨⟨Z624,Z4371,Z624,Z624⟩,⟨(R Z1390 u123 123),(R Z5392 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2230,Z3375⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,Z6986,Z1659,Z1659⟩,(R u127 Z2430 127),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z7337,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2664 u123 123)⟩,⟨⟨Z387,(R Z4170 u84 84),Z387,Z387⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨(R u100 Z2073 100),Z7674,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2923⟩,⟨⟨(R u30 Z655 30),Z4451,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5608,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u124 Z2274 124),Z3428⟩,⟨⟨Z811,(R (R (R Z4788 u12 12) u76 76) u90 90),Z811,Z811⟩,⟨Z1729,Z7056,Z1729,Z1729⟩,(R (R Z2475 u46 46) u64 64),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R (R Z4815 u12 12) u76 76),Z887,Z887⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z7097 u28 28),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R u57 Z2518 57)⟩,⟨⟨Z298,(R (R Z3995 u12 12) u76 76),Z298,Z298⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨Z1972,Z7501,Z1972,Z1972⟩,Z2738⟩,⟨⟨Z473,(R Z4256 u90 90),Z473,Z473⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,(R (R Z2157 u46 46) u58 58),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4699,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1578 u63 63),Z6894,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2339,Z3517⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3782,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z940 u3 3),(R (R Z4850 u12 12) u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u100 Z1856 100),Z7195,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2602⟩,⟨⟨(R u71 Z324 71),(R (R Z4024 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5105 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z7579,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2838⟩,⟨⟨Z535,(R Z4291 u90 90),Z535,Z535⟩,⟨(R Z1365 u28 28),(R Z5344 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2196,Z3323⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,Z6933,Z1600,Z1600⟩,Z2396,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R Z4873 u12 12) u76 76),Z983,Z983⟩,⟨Z1899,Z7294,Z1899,Z1899⟩,Z2642⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4107 u117 117),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1172 71),(R Z5199 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z7613,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2897⟩,⟨⟨Z632,Z4399,Z632,Z632⟩,⟨(R u124 Z1427 124),Z5435,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R Z2240 u123 123),Z3384⟩,⟨⟨Z788,(R (R Z4770 u12 12) u76 76),Z788,Z788⟩,⟨(R u1 Z1675 1),(R Z6993 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2438,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4907 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,(R Z7357 u28 28),Z1951,Z1951⟩,Z2670⟩,⟨⟨(R u65 Z415 65),(R Z4191 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,Z5238,Z1206,Z1206⟩,⟨Z2080,Z7703,Z2080,Z2080⟩,(R Z2929 u128 128)⟩,⟨⟨(R u30 Z664 30),Z4535,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5626,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u124 (R u100 Z2282 100) 124),Z3445⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1739 100),Z7063,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2481,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z4800 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z7073,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2489⟩,⟨⟨Z284,(R (R Z3974 u12 12) u76 76),Z284,Z284⟩,⟨(R u30 Z1078 30),Z4924,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1956,Z7418,Z1956,Z1956⟩,Z2693⟩,⟨⟨(R u65 Z427 65),Z4203,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,Z5244,Z1217,Z1217⟩,⟨(R u121 Z2112 121),(R Z7749 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z682,Z4603,Z682,Z682⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5743 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2318 u46 46) u61 61),Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4820 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1796 100),Z7123,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z308 7),(R (R Z4008 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R Z5062 u84 84),Z1114,Z1114⟩,⟨Z1977,Z7515,Z1977,Z1977⟩,(R u126 Z2809 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4263 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),(R Z5327 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2173,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z4736 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1583 127),Z6899,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2347 u125 125),Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z4856 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 (R Z1868 u68 68) 100),Z7216,(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,(R Z2611 u122 122)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5138 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z7588 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2851 u63 63)⟩,⟨⟨Z545,(R (R Z4300 u90 90) u117 117),Z545,Z545⟩,⟨Z1373,(R Z5349 u90 90),Z1373,Z1373⟩,Z2217,Z3352⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,Z6953,Z1638,Z1638⟩,Z2412,Z3609⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z3828,(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨Z1032,(R (R Z4883 u12 12) u76 76),Z1032,Z1032⟩,⟨(R Z1922 u117 117),Z7314,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2651⟩,⟨⟨(R u71 Z362 71),(R Z4131 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1189,(R (R Z5204 u90 90) u117 117),Z1189,Z1189⟩,⟨(R u100 Z2062 100),Z7625,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2907⟩,⟨⟨Z646,Z4427,Z646,Z646⟩,⟨Z1461,Z5515,Z1461,Z1461⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3412⟩,⟨⟨Z804,(R (R Z4777 u12 12) u76 76),Z804,Z804⟩,⟨(R u65 Z1698 65),Z7027,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z2446 127),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4805 u12 12) u76 76),Z859,Z859⟩,⟨(R u100 Z1754 100),Z7084,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2503 u128 128)⟩,⟨⟨Z290,(R (R (R Z3980 u12 12) u76 76) u84 84),Z290,Z290⟩,⟨(R u30 Z1084 30),(R Z4939 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1962,Z7489,Z1962,Z1962⟩,(R u100 Z2698 100)⟩,⟨⟨Z436,Z4227,Z436,Z436⟩,⟨Z1228,Z5268,Z1228,Z1228⟩,(R u121 Z2121 121),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z691,Z4639,Z691,Z691⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6887,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2322,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4830 u12 12) u76 76),Z917,Z917⟩,⟨(R u100 Z1845 100),Z7147,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2576⟩,⟨⟨(R u7 Z316 7),(R (R Z4014 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R (R Z5074 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),(R Z7526 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2816 126)⟩,⟨⟨Z506,(R Z4275 u90 90),Z506,Z506⟩,⟨(R Z1282 u90 90),(R Z5333 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2185 u122 122),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z722 7),(R (R Z4742 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z6919,Z1590,Z1590⟩,(R u126 Z2384 126),Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z4863 u12 12) u76 76),Z969,Z969⟩,⟨Z1873,Z7225,Z1873,Z1873⟩,Z2620⟩,⟨⟨(R u71 Z333 71),Z4055,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5173 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z7592 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2868 127)⟩,⟨⟨Z620,Z4316,Z620,Z620⟩,⟨Z1381,(R Z5379 u90 90),Z1381,Z1381⟩,Z2224,Z3359⟩,⟨⟨Z773,(R (R (R Z4761 u12 12) u76 76) u84 84),Z773,Z773⟩,⟨(R (R Z1655 u94 94) u128 128),Z6967,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2426 u63 63),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R Z4889 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1928,Z7328,Z1928,Z1928⟩,(R Z2660 u123 123)⟩,⟨⟨(R u71 Z369 71),(R Z4159 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,Z5222,Z1195,Z1195⟩,⟨Z2070,(R Z7647 u28 28),Z2070,Z2070⟩,Z2914⟩,⟨⟨Z652,Z4442,Z652,Z652⟩,⟨Z1487,(R Z5562 u117 117),Z1487,Z1487⟩,(R u100 Z2270 100),Z3424⟩,⟨⟨Z808,(R (R (R Z4784 u12 12) u76 76) u90 90),Z808,Z808⟩,⟨(R u65 Z1704 65),Z7039,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2461,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R (R (R Z4809 u12 12) u76 76) u117 117),Z877,Z877⟩,⟨Z1765,Z7091,Z1765,Z1765⟩,Z2507⟩,⟨⟨Z295,(R (R Z3990 u12 12) u76 76),Z295,Z295⟩,⟨(R u30 Z1093 30),(R Z4949 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1968,Z7494,Z1968,Z1968⟩,(R u124 (R u100 Z2706 100) 124)⟩,⟨⟨Z460,(R Z4239 u117 117),Z460,Z460⟩,⟨Z1232,Z5285,Z1232,Z1232⟩,Z2131,(R u124 Z3117 124)⟩,⟨⟨(R Z701 u94 94),Z4675,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1558,(R Z6891 u28 28),Z1558,Z1558⟩,Z2332,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,(R (R (R Z4834 u12 12) u76 76) u117 117),Z926,Z926⟩,⟨(R u100 Z1850 100),Z7163,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u71 Z320 71),(R (R Z4020 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z7572,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2826⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4286 u90 90),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1358,(R Z5341 u90 90),Z1358,Z1358⟩,Z2189,Z3319⟩,⟨⟨(R u71 Z736 71),(R (R Z4746 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1595 127),Z6929,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u126 Z2391 126),Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R (R Z4869 u12 12) u76 76),Z977,Z977⟩,⟨Z1893,Z7274,Z1893,Z1893⟩,Z2635⟩,⟨⟨(R u7 Z337 7),Z4071,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,(R Z7596 u28 28),Z2044,Z2044⟩,Z2884⟩,⟨⟨Z625,Z4372,Z625,Z625⟩,⟨(R Z1391 u123 123),(R (R Z5393 u90 90) u117 117),(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2233,Z3376⟩,⟨⟨Z782,(R (R (R Z4765 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨(R u1 Z1663 1),Z6987,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 Z2433 127),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z4895 u12 12) u76 76),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),Z7338,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2665 u123 123)⟩,⟨⟨(R u1 Z389 1),(R Z4172 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1201,Z5232,Z1201,Z1201⟩,⟨(R u100 Z2074 100),Z7675,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z2925 u128 128)⟩,⟨⟨Z657,(R Z4455 u117 117),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),Z5609,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u124 (R u100 Z2276 100) 124),Z3430⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),Z7059,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2477 u46 46) u64 64),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z4816 u12 12) u76 76),Z897,Z897⟩,⟨(R (R Z1790 u3 3) u36 36),Z7103,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z3996 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1106,Z5013,Z1106,Z1106⟩,⟨Z1973,Z7503,Z1973,Z1973⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z484,(R Z4258 u90 90),Z484,Z484⟩,⟨(R u57 Z1239 57),(R Z5294 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2159 u46 46) u58 58),(R u124 (R (R Z3121 u122 122) u123 123) 124)⟩,⟨⟨Z705,(R Z4711 u117 117),Z705,Z705⟩,⟨(R Z1579 u63 63),Z6895,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2342 u125 125),Z3519⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u3 3),(R (R Z4852 u12 12) u76 76),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u100 Z1858 100),Z7198,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2605⟩,⟨⟨(R u71 Z325 71),(R (R Z4026 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5116 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z7581,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2847 u63 63)⟩,⟨⟨(R Z540 u76 76),(R Z4292 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1368,(R Z5345 u90 90),Z1368,Z1368⟩,Z2198,Z3326⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,Z6934,Z1606,Z1606⟩,Z2401,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z986 4),(R (R Z4877 u12 12) u76 76),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1908,Z7295,Z1908,Z1908⟩,Z2643⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4111,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1174 71),(R Z5200 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u36 36),Z7614,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z635,Z4403,Z635,Z635⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2241 u123 123),Z3385⟩,⟨⟨Z794,(R (R Z4771 u12 12) u76 76),Z794,Z794⟩,⟨(R u65 Z1689 65),(R Z6995 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z2439 127),Z3649⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1074 u117 117),(R Z4908 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1952,Z7383,Z1952,Z1952⟩,Z2673⟩,⟨⟨(R u65 Z418 65),(R Z4192 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1207,Z5239,Z1207,Z1207⟩,⟨Z2083,Z7719,Z2083,Z2083⟩,(R Z2930 u128 128)⟩,⟨⟨(R u30 Z666 30),(R Z4539 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5627,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u124 (R u100 Z2285 100) 124),Z3446⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1740 100),Z7066,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2482,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4802 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1750 100),Z7075,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2495⟩,⟨⟨Z287,(R (R Z3975 u12 12) u76 76),Z287,Z287⟩,⟨Z1079,Z4932,Z1079,Z1079⟩,⟨Z1957,Z7428,Z1957,Z1957⟩,(R u124 Z2694 124)⟩,⟨⟨(R u65 Z428 65),Z4211,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5258,Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z7753 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z683,Z4627,Z683,Z683⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6884,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2319 u46 46) u61 61),Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4821 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1797 100),Z7126,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4010 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R Z5063 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z7516,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R Z491 u90 90),(R Z4264 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R Z5329 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2177,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z716 7),(R (R Z4737 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1586 127),Z6900,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u126 Z2377 126),Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4860 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 (R Z1869 u68 68) 100),(R Z7217 u28 28),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,(R Z2612 u122 122)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5148 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z7589 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z2856 127)⟩,⟨⟨Z599,(R Z4303 u90 90),Z599,Z599⟩,⟨Z1375,(R Z5366 u90 90),Z1375,Z1375⟩,Z2219,Z3353⟩,⟨⟨Z754,(R (R (R Z4758 u12 12) u76 76) u84 84),Z754,Z754⟩,⟨Z1640,Z6960,Z1640,Z1640⟩,(R Z2422 u63 63),Z3610⟩⟩,⟨⟨⟨(R (R (R u4 (R Z165 u3 3) 4) u12 12) u36 36),Z3829,(R (R (R u4 (R Z165 u3 3) 4) u12 12) u36 36),(R (R (R u4 (R Z165 u3 3) 4) u12 12) u36 36)⟩,⟨Z1034,(R (R Z4884 u12 12) u76 76),Z1034,Z1034⟩,⟨(R Z1923 u117 117),(R Z7322 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2652⟩,⟨⟨(R u71 Z363 71),(R Z4136 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5205 u90 90),Z1191,Z1191⟩,⟨(R u100 Z2067 100),Z7628,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2908⟩,⟨⟨Z647,Z4431,Z647,Z647⟩,⟨(R Z1473 u61 61),(R Z5517 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3413⟩,⟨⟨(R Z805 u76 76),(R (R Z4778 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1700 65),Z7033,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2449,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4806 u12 12) u76 76),Z864,Z864⟩,⟨Z1756,Z7088,Z1756,Z1756⟩,(R Z2504 u128 128)⟩,⟨⟨Z291,(R (R Z3982 u12 12) u76 76),Z291,Z291⟩,⟨(R u30 Z1087 30),(R Z4944 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1963,Z7490,Z1963,Z1963⟩,(R u124 (R u100 Z2700 100) 124)⟩,⟨⟨Z440,Z4231,Z440,Z440⟩,⟨(R Z1229 u84 84),Z5269,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2125 121),(R u57 Z3032 57)⟩,⟨⟨Z693,Z4651,Z693,Z693⟩,⟨Z1553,Z6888,Z1553,Z1553⟩,Z2323,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,(R (R Z4831 u12 12) u76 76),Z919,Z919⟩,⟨(R u100 Z1846 100),Z7154,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4015 u12 12) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5075 u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z7529 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4279 u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u30 Z1305 30),(R Z5334 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2186 u122 122),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z4743 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z6920,Z1591,Z1591⟩,(R u126 Z2386 126),Z3548⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R (R Z4864 u12 12) u76 76) u117 117),Z971,Z971⟩,⟨Z1874,Z7227,Z1874,Z1874⟩,Z2623⟩,⟨⟨Z334,(R Z4059 u90 90),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z7593 u28 28),Z2024,Z2024⟩,(R u127 Z2869 127)⟩,⟨⟨Z621,Z4318,Z621,Z621⟩,⟨Z1384,(R Z5390 u90 90),Z1384,Z1384⟩,Z2226,Z3372⟩,⟨⟨Z774,(R (R (R Z4762 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R (R Z1656 u94 94) u128 128),Z6969,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2427 u63 63),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1049,Z1049⟩,⟨Z1931,Z7330,Z1931,Z1931⟩,(R Z2661 u123 123)⟩,⟨⟨(R u71 Z370 71),(R Z4163 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5225,Z1197,Z1197⟩,⟨Z2071,Z7654,Z2071,Z2071⟩,Z2917⟩,⟨⟨Z653,Z4443,Z653,Z653⟩,⟨Z1490,Z5598,Z1490,Z1490⟩,(R u124 Z2271 124),Z3425⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1706,Z7054,Z1706,Z1706⟩,Z2463,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3738,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z879,(R (R Z4810 u12 12) u76 76),Z879,Z879⟩,⟨(R (R Z1787 u3 3) u36 36),Z7093,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u57 Z2509 57)⟩,⟨⟨Z296,(R (R Z3991 u12 12) u76 76),Z296,Z296⟩,⟨(R Z1099 u54 54),Z4966,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1969,Z7497,Z1969,Z1969⟩,(R u124 (R u100 Z2709 100) 124)⟩,⟨⟨(R Z461 u12 12),Z4243,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1233 u84 84),Z5286,(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2136,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z702 u94 94),Z4683,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1564,Z6892,Z1564,Z1564⟩,Z2334,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z4835 u12 12) u76 76),Z935,Z935⟩,⟨(R u100 Z1852 100),Z7168,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2590⟩,⟨⟨(R u71 Z321 71),(R (R Z4022 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5095 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z7573,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2831⟩,⟨⟨(R Z519 u3 3),(R Z4287 u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1363 u28 28),(R Z5342 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2191,Z3321⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1597 127),Z6931,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u126 Z2393 126),Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z980 4),(R (R Z4870 u12 12) u76 76),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1894,Z7283,Z1894,Z1894⟩,Z2637⟩,⟨⟨(R u7 Z338 7),Z4100,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5197 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),Z7603,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2885⟩,⟨⟨Z628,Z4394,Z628,Z628⟩,⟨(R Z1392 u123 123),(R Z5397 u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R Z2236 u123 123),Z3380⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),Z6988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u127 Z2435 127),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R (R Z4898 u12 12) u76 76) u117 117),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z7347,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2666⟩,⟨⟨(R u1 Z392 1),(R (R Z4176 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,Z5236,Z1203,Z1203⟩,⟨(R u100 Z2075 100),(R Z7692 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u30 Z658 30),Z4459,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5617,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u100 Z2279 100),Z3441⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z7061,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2478 u46 46) u64 64),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R Z4817 u12 12) u76 76),Z909,Z909⟩,⟨(R Z1791 u3 3),Z7105,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z3998 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨Z1974,Z7506,Z1974,Z1974⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4259 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1242 57),(R Z5313 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2161 u46 46) u58 58),(R (R u124 (R Z3123 u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,Z6896,Z1580,Z1580⟩,(R Z2344 u125 125),Z3521⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u3 3),(R (R Z4853 u12 12) u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u100 Z1861 100),Z7202,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R Z2607 u122 122)⟩,⟨⟨(R u71 Z326 71),(R (R Z4027 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5119 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z7583,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2848⟩,⟨⟨(R Z541 u76 76),(R Z4295 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1369,(R Z5346 u90 90),Z1369,Z1369⟩,Z2200,Z3328⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z6937,Z1614,Z1614⟩,Z2402,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z989 4),(R (R Z4878 u12 12) u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,Z7301,Z1919,Z1919⟩,Z2645⟩,⟨⟨(R u7 Z342 7),(R Z4123 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5201 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2057 100),Z7616,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z637,(R Z4407 u117 117),Z637,Z637⟩,⟨Z1447,Z5510,Z1447,Z1447⟩,Z2242,Z3386⟩,⟨⟨Z798,(R (R Z4773 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1692 65),(R Z6996 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z2441 127),Z3651⟩⟩,⟨⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R Z1075 u117 117),(R Z4911 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,Z7388,Z1953,Z1953⟩,Z2679⟩,⟨⟨(R u65 Z421 65),Z4199,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1208,Z5240,Z1208,Z1208⟩,⟨(R u57 Z2086 57),Z7723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u30 Z669 30),Z4543,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5628 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2295,Z3447⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1741 100),Z7068,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2484,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4803 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1751 100),Z7080,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2498⟩,⟨⟨Z288,(R (R Z3976 u12 12) u76 76),Z288,Z288⟩,⟨(R u30 Z1081 30),Z4934,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1959,(R Z7448 u28 28),Z1959,Z1959⟩,(R u100 Z2695 100)⟩,⟨⟨(R u65 Z430 65),Z4215,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5260,Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z7754 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z687,Z4631,Z687,Z687⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6885,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2320 u46 46) u61 61),Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4822 u12 12) u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1799 100),(R Z7132 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2556 u117 117)⟩,⟨⟨(R u7 Z314 7),(R (R Z4011 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5065 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z7518,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4271 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),(R Z5330 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2180,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z719 7),(R (R Z4740 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1588 127),Z6901,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2380 126),Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z4861 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 (R Z1870 u68 68) 100),Z7222,(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,Z2613⟩,⟨⟨(R u71 Z331 71),(R (R Z4038 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z7590 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z2859 127)⟩,⟨⟨Z609,(R Z4304 u90 90),Z609,Z609⟩,⟨Z1378,(R Z5373 u90 90),Z1378,Z1378⟩,Z2220,Z3355⟩,⟨⟨Z758,(R (R (R Z4759 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1649,(R Z6961 u28 28),Z1649,Z1649⟩,Z2423,Z3611⟩⟩,⟨⟨⟨(R (R (R u4 (R Z166 u3 3) 4) u12 12) u36 36),Z3830,(R (R (R u4 (R Z166 u3 3) 4) u12 12) u36 36),(R (R (R u4 (R Z166 u3 3) 4) u12 12) u36 36)⟩,⟨Z1044,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1044,Z1044⟩,⟨Z1924,Z7326,Z1924,Z1924⟩,Z2655⟩,⟨⟨(R u71 Z364 71),(R Z4140 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨(R u100 Z2068 100),Z7637,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2910⟩,⟨⟨Z649,Z4439,Z649,Z649⟩,⟨Z1484,Z5543,Z1484,Z1484⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3415⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),Z7037,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2454,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R (R Z4807 u12 12) u76 76),Z866,Z866⟩,⟨Z1757,Z7089,Z1757,Z1757⟩,(R Z2505 u128 128)⟩,⟨⟨Z293,(R (R (R Z3986 u12 12) u76 76) u90 90),Z293,Z293⟩,⟨Z1088,(R Z4945 u90 90),Z1088,Z1088⟩,⟨Z1965,(R Z7491 u28 28),Z1965,Z1965⟩,(R u124 Z2703 124)⟩,⟨⟨Z450,Z4232,Z450,Z450⟩,⟨(R Z1230 u84 84),Z5270,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u121 Z2126 121),(R u57 Z3033 57)⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨Z1554,Z6889,Z1554,Z1554⟩,Z2325,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R (R Z4832 u12 12) u76 76),Z922,Z922⟩,⟨(R u100 Z1847 100),Z7158,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u71 Z318 71),(R (R Z4018 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),(R (R Z5077 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z7567,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2821 u117 117)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4283 u90 90),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5335 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2187 u122 122),Z3317⟩,⟨⟨(R u7 Z725 7),(R (R Z4744 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1592 127),Z6925,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 Z2388 126),Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z973 4),(R (R Z4865 u12 12) u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1879,Z7232,Z1879,Z1879⟩,Z2629⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4060 u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1163 71),(R Z5193 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z7594 u28 28),Z2030,Z2030⟩,(R Z2874 u117 117)⟩,⟨⟨Z623,Z4370,Z623,Z623⟩,⟨(R Z1389 u123 123),(R Z5391 u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2228,Z3373⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6976,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2428,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R (R Z4891 u12 12) u76 76),Z1050,Z1050⟩,⟨Z1937,Z7332,Z1937,Z1937⟩,(R Z2663 u123 123)⟩,⟨⟨(R Z386 u68 68),(R Z4167 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1198,Z5229,Z1198,Z1198⟩,⟨Z2072,Z7673,Z2072,Z2072⟩,Z2920⟩,⟨⟨Z654,Z4447,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z5600,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u100 Z2273 100),Z3427⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1712,Z7055,Z1712,Z1712⟩,Z2472,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R Z4813 u12 12) u76 76),Z882,Z882⟩,⟨(R (R Z1788 u3 3) u36 36),Z7096,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u57 Z2512 57)⟩,⟨⟨Z297,(R (R Z3994 u12 12) u76 76),Z297,Z297⟩,⟨Z1103,Z4972,Z1103,Z1103⟩,⟨Z1971,Z7499,Z1971,Z1971⟩,Z2735⟩,⟨⟨(R Z462 u12 12),(R Z4254 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1234 u84 84),Z5289,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2151,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z703 u94 94),(R Z4695 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1574,Z6893,Z1574,Z1574⟩,Z2336,Z3515⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨(R Z938 u3 3),(R (R Z4849 u12 12) u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u100 Z1855 100),Z7172,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2599⟩,⟨⟨(R u71 Z322 71),(R (R Z4023 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5102 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z7578 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2832⟩,⟨⟨Z531,(R Z4288 u90 90),Z531,Z531⟩,⟨(R Z1364 u28 28),(R Z5343 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2194,Z3322⟩,⟨⟨(R u71 Z740 71),(R (R Z4748 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1598 127),Z6932,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u126 Z2394 126),Z3570⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3821,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u4 Z982 4),(R (R Z4871 u12 12) u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1897,Z7293,Z1897,Z1897⟩,Z2640⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4103,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1171 71),(R Z5198 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z7607,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2888⟩,⟨⟨Z631,Z4395,Z631,Z631⟩,⟨(R Z1393 u123 123),(R (R Z5399 u90 90) u117 117),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R Z2239 u123 123),Z3382⟩,⟨⟨Z787,(R (R Z4769 u12 12) u76 76),Z787,Z787⟩,⟨(R u1 Z1672 1),Z6990,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 Z2437 127),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4905 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7348,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2667⟩,⟨⟨(R u1 Z398 1),(R Z4190 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,Z5237,Z1205,Z1205⟩,⟨Z2076,(R Z7695 u28 28),Z2076,Z2076⟩,(R Z2928 u128 128)⟩,⟨⟨Z663,Z4531,Z663,Z663⟩,⟨(R Z1499 u125 125),Z5625,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u124 Z2280 124),Z3443⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),Z7062,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2480 u46 46) u64 64),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4818 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1792 100),Z7113,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4006 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,(R (R Z5057 u84 84) u90 90),Z1109,Z1109⟩,⟨Z1975,(R Z7512 u28 28),Z1975,Z1975⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R Z488 u76 76),(R Z4260 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5314 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2162 u46 46) u58 58),(R u126 Z3207 126)⟩,⟨⟨(R u7 Z710 7),(R (R Z4734 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z6897,Z1581,Z1581⟩,(R Z2345 u125 125),Z3522⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R (R Z4854 u12 12) u76 76),Z956,Z956⟩,⟨(R u100 (R Z1866 u68 68) 100),Z7203,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,(R Z2608 u122 122)⟩,⟨⟨(R u71 Z327 71),(R (R Z4028 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5122 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z7584,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z543 u76 76),(R Z4296 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1370,(R Z5347 u90 90),Z1370,Z1370⟩,Z2206,Z3335⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u30 Z1620 30),Z6947,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2405,Z3596⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3826,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R Z992 u28 28),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1920 u117 117),Z7308,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2646⟩,⟨⟨(R u7 Z343 7),(R (R Z4127 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z5202 u90 90),Z1182,Z1182⟩,⟨Z2058,Z7619,Z2058,Z2058⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z641,(R Z4408 u117 117),Z641,Z641⟩,⟨(R u30 Z1455 30),Z5511,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2243,Z3388⟩,⟨⟨Z799,(R (R Z4774 u12 12) u76 76),Z799,Z799⟩,⟨(R u65 Z1694 65),Z7018,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 Z2443 127),Z3661⟩⟩,⟨⟨⟨Z269,(R Z3903 u84 84),Z269,Z269⟩,⟨Z1076,(R Z4921 u90 90),Z1076,Z1076⟩,⟨Z1954,Z7412,Z1954,Z1954⟩,(R Z2689 u36 36)⟩,⟨⟨(R u65 Z422 65),Z4200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z5242,Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z7742 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z679,Z4571,Z679,Z679⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5629,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2310,Z3469⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z7069,Z1743,Z1743⟩,Z2485,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35854 ok35854)
